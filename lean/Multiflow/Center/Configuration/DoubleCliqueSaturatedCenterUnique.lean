import Multiflow.Center.Configuration.DoubleCliqueSaturatedCenterPrice

/-! On a network without positive terminal-to-terminal edges, the cost of
any constant ordinary label is determined by the individual terminal degrees.
Strict root balance makes every constant noncentral label strictly more expensive. -/
namespace Multiflow.DoubleClique.Island.SaturatedCenter
noncomputable section
open scoped Classical
open private constant_of_walk from Multiflow.Existence.Splitting.DoubleCliqueNoSleeves
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- Twice the physical dual cost is the doubled root-distance row weighted
by the actual supply degree at each terminal. -/
theorem constant_cost (nd : NoSleeves.NoDirect c) (f : Pinned G) (q : Site n m)
    (constant : ∀ v, CutParity.Ordinary G v → f.val v = q) :
    2 * pinnedCost c f = cost (fun i => (degree G c (G.terminal (.inl i)) : ℝ))
      (fun j => (degree G c (G.terminal (.inr j)) : ℝ)) q := by
  let fee (t : Terminal n m) := (siteDist (natural t) q : ℝ)
  let atSite (v : Fin G.nV) := ∑ t, if v = G.terminal t then fee t else 0
  have atPin (t : Terminal n m) : atSite (G.terminal t) = fee t := by
    cases t <;> simp [atSite,G.terminal_injective.eq_iff]
  have away (v) (h : CutParity.Ordinary G v) : atSite v = 0 := by
    have hn (t : Terminal n m) : v ≠ G.terminal t := h t
    simp only [atSite,hn,if_false,Finset.sum_const_zero]
  have each (e : Fin G.nE) :
      2 * (lengthOf f.val e * (c e : ℝ)) =
        (atSite (G.edge e).1 + atSite (G.edge e).2) * c e := by
    let u := (G.edge e).1
    let v := (G.edge e).2
    change 2 * ((siteDist (f.val u) (f.val v) : ℝ) / 2 * c e) = (atSite u + atSite v) * c e
    by_cases hu : ∃ t, u = G.terminal t <;> by_cases hv : ∃ t, v = G.terminal t
    · obtain ⟨s,hs⟩ := hu
      obtain ⟨t,ht⟩ := hv
      have zero := nd e s t (Or.inl (Prod.ext hs ht))
      simp [zero]
    · obtain ⟨s,hs⟩ := hu
      have ov : CutParity.Ordinary G v := fun t h => hv ⟨t,h⟩
      rw [hs,f.property,constant v ov,away v ov,atPin]
      dsimp [fee]
      ring
    · obtain ⟨t,ht⟩ := hv
      have ou : CutParity.Ordinary G u := fun s h => hu ⟨s,h⟩
      rw [ht,f.property,constant u ou,away u ou,atPin,siteDist_symm q]
      dsimp [fee]
      ring
    · have ou : CutParity.Ordinary G u := fun s h => hu ⟨s,h⟩
      have ov : CutParity.Ordinary G v := fun t h => hv ⟨t,h⟩
      simp [constant u ou,constant v ov,away u ou,away v ov,(siteDist_eq_zero q q).mpr rfl]
  change 2 * (∑ e, lengthOf f.val e * (c e : ℝ)) = _
  rw [Finset.mul_sum]
  simp_rw [each]
  calc
    _ = ∑ t, fee t * (degree G c (G.terminal t) : ℝ) := by
      unfold degree
      push_cast
      simp_rw [Finset.mul_sum, mul_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      have term (u : Fin G.nV) :
          (∑ t, fee t * (if u = G.terminal t then (c e : ℝ) else 0)) = atSite u * c e := by
        unfold atSite
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : u = G.terminal t <;> simp [h]
      rw [Finset.sum_add_distrib,term,term,add_mul]
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

/-- A natural label incurs that root's full dominance slack; a midpoint
incurs half the sum of the two selected root slacks. -/
theorem constant_cost_gap (nd : NoSleeves.NoDirect c) (f : Pinned G) (q : Site n m)
    (constant : ∀ v, CutParity.Ordinary G v → f.val v = q) :
    let red := fun i => (degree G c (G.terminal (.inl i)) : ℝ)
    let blue := fun j => (degree G c (G.terminal (.inr j)) : ℝ)
    2 * (pinnedCost c f - terminalCeiling G c) =
      match q with
      | .center => 0
      | .left a => 2 * dominance red a
      | .right b => 2 * dominance blue b
      | .midpoint a b => dominance red a + dominance blue b := by
  dsimp only
  have allCenter (v) (h : CutParity.Ordinary G v) := pin_ordinary h
  rw [mul_sub,constant_cost nd f q constant,← NoSleeves.center_cost c nd (pin G) allCenter,
      constant_cost nd (pin G) .center allCenter]
  cases q <;> exact neutral_slack _ _ _

theorem constant_strict (nd : NoSleeves.NoDirect c) (f : Pinned G) (q : Site n m)
    (constant : ∀ v, CutParity.Ordinary G v → f.val v = q) (noncentral : q ≠ .center)
    (red : ∀ i, 2 * degree G c (G.terminal (.inl i)) < ∑ a, degree G c (G.terminal (.inl a)))
    (blue : ∀ j, 2 * degree G c (G.terminal (.inr j)) < ∑ b, degree G c (G.terminal (.inr b))) :
    terminalCeiling G c < pinnedCost c f := by
  have rd (i : Fin n) : 0 < dominance (fun a => (degree G c (G.terminal (.inl a)) : ℝ)) i := by
    unfold dominance
    apply sub_pos.mpr
    dsimp only
    exact_mod_cast red i
  have bl (j : Fin m) : 0 < dominance (fun b => (degree G c (G.terminal (.inr b)) : ℝ)) j := by
    unfold dominance
    apply sub_pos.mpr
    dsimp only
    exact_mod_cast blue j
  have eq := constant_cost_gap nd f q constant
  cases q with
  | center => exact (noncentral rfl).elim
  | left a => dsimp only at eq; linarith [rd a]
  | right b => dsimp only at eq; linarith [bl b]
  | midpoint a b => dsimp only at eq; linarith [rd a,bl b]

/-- A connected ordinary kernel with no positively priced live ordinary
edge forces every minimizing labeling to coincide with the canonical pin
on all vertices, including the true terminals. -/
theorem eq_pin_of_minimizer (nd : NoSleeves.NoDirect c) (connected : NoSleeves.Connected c)
    (absent : NoSleeves.Absent c)
    (red : ∀ i, 2 * degree G c (G.terminal (.inl i)) < ∑ a, degree G c (G.terminal (.inl a)))
    (blue : ∀ j, 2 * degree G c (G.terminal (.inr j)) < ∑ b, degree G c (G.terminal (.inr b)))
    (f : Pinned G) (hf : f ∈ minimizers G c) : f = pin G := by
  apply Subtype.ext
  funext u
  by_cases ord : CutParity.Ordinary G u
  · rw [pin_ordinary ord]
    by_contra ne
    have same (v) (ov : CutParity.Ordinary G v) : f.val v = f.val u := by
      obtain ⟨xs,walk,inside⟩ := connected v u ov ord
      exact constant_of_walk c f hf xs walk (fun e he =>
        absent e (inside e he).1 (inside e he).2.1 (inside e he).2.2)
    have gap := constant_strict nd f (f.val u) same ne red blue
    have bound := (mem_minimizers c f).mp hf (pin G)
    exact (not_le_of_gt gap) (bound.trans (cost_le_ceiling (G:=G) (c:=c)))
  · unfold CutParity.Ordinary at ord
    push_neg at ord
    obtain ⟨t,rfl⟩ := ord
    rw [f.property,(pin G).property]

theorem minimizers_singleton (nd : NoSleeves.NoDirect c) (connected : NoSleeves.Connected c)
    (absent : NoSleeves.Absent c)
    (red : ∀ i, 2 * degree G c (G.terminal (.inl i)) < ∑ a, degree G c (G.terminal (.inl a)))
    (blue : ∀ j, 2 * degree G c (G.terminal (.inr j)) < ∑ b, degree G c (G.terminal (.inr b)))
    (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F) :
    minimizers G c = {pin G} := by
  ext f
  simp only [Finset.mem_singleton]
  constructor
  · exact eq_pin_of_minimizer nd connected absent red blue f
  · rintro rfl
    exact (pin_minimum F valid sat).1

/-- Conversely a singleton center minimum assigns zero aggregate price to
every ordinary edge, even if the ordinary kernel has several components. -/
theorem absent_of_singleton (single : minimizers G c = {pin G}) : NoSleeves.Absent c := by
  intro e _ left right
  apply (cutLength_zero_iff c e).2
  intro f hf
  rw [single,Finset.mem_singleton] at hf
  subst f
  exact (pin_ordinary left).trans (pin_ordinary right).symm

theorem center_failure_absent_iff_singleton (C : CenterFailure n m)
    (nd : NoSleeves.NoDirect C.c) (connected : NoSleeves.Connected C.c) :
    NoSleeves.Absent C.c ↔ minimizers C.G C.c = {pin C.G} := by
  obtain ⟨F,valid,sat⟩ := C.realSaturation
  exact ⟨fun h => minimizers_singleton nd connected h C.redStrict C.blueStrict F valid sat,
    absent_of_singleton⟩

end
end Multiflow.DoubleClique.Island.SaturatedCenter

