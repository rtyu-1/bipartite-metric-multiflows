import Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

/-! When one red terminal accounts for half the red degree, every positive
red route of a saturated stock has that terminal as an endpoint. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

private def redHits (s t : Terminal n m) (i : Fin n) : ℕ :=
  (if s = .inl i then 1 else 0) + (if t = .inl i then 1 else 0)

private def missedEnds (a : Fin n) : Terminal n m → Terminal n m → ℕ
  | .inl i, .inl j => if i ≠ a ∧ j ≠ a then 2 else 0
  | _, _ => 0

private theorem red_count_eq (a : Fin n) {s t : Terminal n m}
    (ne : s ≠ t) (same : dist s t = 2) :
    (∑ i, redHits s t i) = 2 * redHits s t a + missedEnds a s t := by
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have ij : i ≠ j := fun h => ne (congrArg Sum.inl h)
      have once (v : Fin n) : (∑ z, if v = z then 1 else 0 : ℕ) = 1 := by simp
      simp only [redHits, Sum.inl.injEq, Finset.sum_add_distrib, once, missedEnds]
      by_cases hi : i = a <;> by_cases hj : j = a <;> simp_all
    | inr j => simp [dist] at same
  | inr i =>
    cases t with
    | inl j => simp [dist] at same
    | inr j => simp [redHits, missedEnds]

private theorem red_account (a : Fin n) (F : Stock G)
    (nn : ∀ x ∈ F, 0 ≤ x.2) (same : ∀ x ∈ F, 0 < x.2 → dist x.1.src x.1.dst = 2) :
    (∑ i : Fin n, terminalLoad F (.inl i)) =
      2 * terminalLoad F (.inl a) + (F.map fun x => (missedEnds a x.1.src x.1.dst : ℝ) * x.2).sum := by
  induction F with
  | nil => simp [terminalLoad]
  | cons x rest ih =>
    have cons_load (i : Fin n) : terminalLoad (x :: rest) (.inl i) =
        (redHits x.1.src x.1.dst i : ℝ) * x.2 + terminalLoad rest (.inl i) := rfl
    have head : (∑ i, (redHits x.1.src x.1.dst i : ℝ)) * x.2 =
        2 * ((redHits x.1.src x.1.dst a : ℝ) * x.2) +
        (missedEnds a x.1.src x.1.dst : ℝ) * x.2 := by
      rcases (nn x List.mem_cons_self).eq_or_lt with hz | hp
      · simp [← hz]
      · have h : (∑ i, (redHits x.1.src x.1.dst i : ℝ)) =
            2 * (redHits x.1.src x.1.dst a : ℝ) + (missedEnds a x.1.src x.1.dst : ℝ) := by
          exact_mod_cast red_count_eq a x.1.distinct (same x List.mem_cons_self hp)
        rw [h, add_mul, mul_assoc]
    have tail := ih (fun y hy => nn _ (List.mem_cons_of_mem x hy))
      (fun y hy => same _ (List.mem_cons_of_mem x hy))
    simp_rw [cons_load]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, head, tail]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- A saturated same-color stock pairs every unit at a red root
with a unit at another red root. -/
theorem saturated_red_degree_le {F : Stock G} {c : Fin G.nE → ℕ}
    (valid : Feasible G c F) (sat : SaturatedPairing G c F) (a : Fin n) :
    2 * degree G c (G.terminal (.inl a)) ≤ ∑ i : Fin n, degree G c (G.terminal (.inl i)) := by
  let mass (y : Route G × ℝ) := (missedEnds a y.1.src y.1.dst : ℝ) * y.2
  have nn : 0 ≤ (F.map mass).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (valid.1 _ hy)
  have acc := red_account a F valid.1 sat.2
  change _ = _ + (F.map mass).sum at acc
  have le : 2 * terminalLoad F (.inl a) ≤ ∑ i : Fin n, terminalLoad F (.inl i) := by linarith
  simp_rw [sat.1] at le
  exact_mod_cast le

theorem dominant_red_incident {F : Stock G} {c : Fin G.nE → ℕ}
    (valid : Feasible G c F) (sat : SaturatedPairing G c F) (a : Fin n)
    (balance : 2 * degree G c (G.terminal (.inl a)) =
      ∑ i : Fin n, degree G c (G.terminal (.inl i)))
    (x : Route G × ℝ) (hx : x ∈ F) (hp : 0 < x.2) {i j : Fin n}
    (hs : x.1.src = .inl i) (ht : x.1.dst = .inl j) :
    x.1.src = .inl a ∨ x.1.dst = .inl a := by
  have equal : 2 * terminalLoad F (.inl a) = ∑ i : Fin n, terminalLoad F (.inl i) := by
    simp_rw [sat.1]
    exact_mod_cast balance
  let missed (y : Route G × ℝ) := (missedEnds a y.1.src y.1.dst : ℝ) * y.2
  have zero : (F.map missed).sum = 0 := by
    have acc := red_account a F valid.1 sat.2
    change _ = _ + (F.map missed).sum at acc
    linarith
  have term : missed x ≤ (F.map missed).sum := by
    apply List.single_le_sum _ (missed x) (List.mem_map_of_mem (f := missed) hx)
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (valid.1 _ hy)
  rw [zero] at term
  by_contra! avoid
  have hi : i ≠ a := fun h => avoid.1 (hs.trans (congrArg Sum.inl h))
  have hj : j ≠ a := fun h => avoid.2 (ht.trans (congrArg Sum.inl h))
  simp [missed, missedEnds, hs, ht, hi, hj] at term
  linarith

end Multiflow.DoubleClique
