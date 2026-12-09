import Multiflow.Results.Unweighted.DoubleCliqueUnweightedColourBudgets
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingCuts

/-! The one-colour free packing value at integral capacities is half the
sum of the minimum isolating cut capacities at its terminals. -/
namespace Multiflow.DoubleClique.SameColourPacking

open Island IsolatingCuts
open scoped Classical
variable {n m r : ℕ}

private theorem shore_exists (G : Network n m) (c : Fin G.nE → ℕ) (t : Terminal n m) :
    ∃ k : ℕ, ∃ X : Finset (Fin G.nV), (∀ s, G.terminal s ∈ X ↔ s = t) ∧ capacity G c X = k :=
  ⟨_,{G.terminal t},fun s => by simp [G.terminal_injective.eq_iff],rfl⟩

noncomputable def singletonCut (G : Network n m) (c : Fin G.nE → ℕ) (t : Terminal n m) : ℕ :=
  Nat.find (shore_exists G c t)

theorem singletonCut_attained (G : Network n m) (c : Fin G.nE → ℕ) (t : Terminal n m) :
    ∃ X : Finset (Fin G.nV), (∀ s, G.terminal s ∈ X ↔ s = t) ∧ capacity G c X = singletonCut G c t :=
  Nat.find_spec (shore_exists G c t)

theorem singletonCut_le (G : Network n m) (c : Fin G.nE → ℕ) (t : Terminal n m)
    (X : Finset (Fin G.nV)) (isolates : ∀ s, G.terminal s ∈ X ↔ s = t) :
    singletonCut G c t ≤ capacity G c X :=
  Nat.find_min' (shore_exists G c t) ⟨X,isolates,rfl⟩

private noncomputable def separator (a b : Prop) : ℝ := if a ↔ b then 0 else 1

private theorem separator_step (a b c : Prop) :
    separator a c - separator a b ≤ separator b c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [separator,ha,hb,hc]

private theorem cut_dual {G : Network r 0} (c : Fin G.nE → ℕ) {F : Stock G} (feas : Feasible G c F) :
    value F ≤ ∑ t, (singletonCut G c t : ℝ) := by
  choose shore terminal price using singletonCut_attained G c
  let toll (t : Terminal r 0) (e : Fin G.nE) :=
    separator ((G.edge e).1 ∈ shore t) ((G.edge e).2 ∈ shore t)
  let length (e : Fin G.nE) := ∑ t, toll t e
  let pin (s : Terminal r 0) (v : Fin G.nV) :=
    ∑ t, separator (G.terminal s ∈ shore t) (v ∈ shore t)
  have nonneg (e) : 0 ≤ length e := Finset.sum_nonneg fun t _ => by
    unfold toll separator
    split <;> norm_num
  have edge (s : Terminal r 0) (e u v) (h : G.Joins e u v) :
      pin s v - pin s u ≤ length e := by
    unfold pin length
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro t _
    rcases h with h | h
    · simpa only [toll,h] using separator_step (G.terminal s ∈ shore t) (u ∈ shore t) (v ∈ shore t)
    · have sym : separator (u ∈ shore t) (v ∈ shore t) = separator (v ∈ shore t) (u ∈ shore t) := by
        by_cases hu : u ∈ shore t <;> by_cases hv : v ∈ shore t <;> simp [separator,hu,hv]
      simpa only [toll,h,← sym] using separator_step (G.terminal s ∈ shore t) (u ∈ shore t) (v ∈ shore t)
  have boundary (s t : Terminal r 0) : (dist s t : ℝ) ≤ pin s (G.terminal t) - pin s (G.terminal s) := by
    rcases s with s | s
    · rcases t with t | t
      · by_cases eq : s = t
        · subst t; simp [dist]
        · have ne : (Sum.inl s : Terminal r 0) ≠ Sum.inl t := fun h => eq (Sum.inl.inj h)
          have calcRow (j : Terminal r 0) :
              separator (Sum.inl s = j) (Sum.inl t = j) =
              (if Sum.inl s = j then 1 else 0) + (if Sum.inl t = j then 1 else 0) := by
            by_cases a : Sum.inl s = j <;> by_cases b : Sum.inl t = j <;> simp_all [separator]
          simp only [pin,terminal,calcRow,Finset.sum_add_distrib]
          norm_num [separator,dist,eq,eq_comm]
      · exact Fin.elim0 t
    · exact Fin.elim0 s
  have upper := weakDuality (admissible_of_potentials length nonneg pin edge boundary) feas
  apply upper.trans_eq
  unfold dualCost length
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← price t]
  unfold IsolatingCuts.capacity
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  unfold toll separator
  split <;> simp_all

open private HiraiPaths.includeSame HiraiPaths.ofSame HiraiPaths.same_load HiraiPaths.same_value
  HiraiPaths.project_weights from Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer
open private one_colour_value from Multiflow.Results.Unweighted.DoubleCliqueUnweightedColourBudgets
open private HiraiPaths.include_load HiraiPaths.include_value from Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths

/-- Each feasible packing pays one unit against an isolating cut for each
of its two distinct endpoints. Interior terminal visits are allowed. -/
theorem two_mass_le_isolatingSum {G : Network r 0} {c : Fin G.nE → ℕ} {F : Packing G}
    (h : Valid c F) : 2 * mass F ≤ ∑ t, (singletonCut G c t : ℝ) := by
  have fv : HiraiPaths.Valid c (HiraiPaths.includeSame F) := by
    refine ⟨?_,fun e => (HiraiPaths.same_load F e).le.trans (h.2 e)⟩
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact h.1 a ha
  have lo := HiraiPaths.cutStock_value _ fv.1
  rw [one_colour_value,HiraiPaths.same_value] at lo
  exact lo.trans (cut_dual c (HiraiPaths.cutStock_valid fv))

private def padTag : Terminal r 0 → Terminal r 1
  | .inl i => .inl i
  | .inr i => Fin.elim0 i

private def padSite (G : Network r 0) : Terminal r 1 → Fin (G.nV+1)
  | .inl i => (G.terminal (.inl i)).succ
  | .inr _ => 0

private def padBlue (G : Network r 0) : Padding G r 1 where
  size := G.nV + 1
  vertex := ⟨Fin.succ,Fin.succ_injective _⟩
  tag := ⟨padTag,by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i⟩
  site := ⟨padSite G,by
    rintro (i|i) (j|j) eq
    · have h := G.terminal_injective (Fin.succ_injective _ eq)
      exact congrArg Sum.inl (Sum.inl.inj h)
    · exact False.elim (Fin.succ_ne_zero _ eq)
    · exact False.elim (Fin.succ_ne_zero _ eq.symm)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)⟩
  commute := by rintro (i|i); rfl; exact Fin.elim0 i
  oldSite := by
    rintro (i|i) _ eq
    · exact ⟨.inl i,rfl⟩
    · exact False.elim (Fin.succ_ne_zero _ eq.symm)
  metric := by
    rintro (i|i) (j|j)
    · rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

open private Padding.stock_surjective from Multiflow.Model.TerminalMetrics.DoubleCliquePadding

private theorem attaining_stock (hr : 0 < r) (G : Network r 0) (c : Fin G.nE → ℕ) :
    ∃ F : Stock G, Feasible G c F ∧ (∑ t, (singletonCut G c t : ℝ)) ≤ value F := by
  let D := padBlue G
  let q : Terminal r 1 → ℕ := Sum.elim (fun i => singletonCut G c (.inl i)) (fun _ => 0)
  have off : ∀ t, terminalBlue t ≠ false → q t = 0 := by rintro (i|i) h; exact (h rfl).elim; rfl
  have cuts (t : Terminal r 1) (red : terminalBlue t = false) (X : Finset (Fin D.network.nV))
      (iso : ∀ s, D.network.terminal s ∈ X ↔ s = t) : q t ≤ capacity D.network c X := by
    rcases t with i | i
    · let Y := Finset.univ.filter (fun v : Fin G.nV => D.vertex v ∈ X)
      have hy (s : Terminal r 0) : G.terminal s ∈ Y ↔ s = .inl i := by
        rcases s with j | j
        · simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and,← D.commute]
          exact (iso (.inl j)).trans ⟨fun eq => congrArg Sum.inl (Sum.inl.inj eq),
            fun eq => congrArg Sum.inl (Sum.inl.inj eq)⟩
        · exact Fin.elim0 j
      have equal : capacity G c Y = capacity D.network c X := by
        simp [capacity,Y,Padding.network]
      exact (singletonCut_le G c (.inl i) Y hy).trans_eq equal
    · cases red
  obtain ⟨J, jv, lower⟩ := stock_of_cuts (pinned_minmax D.network hr (by decide)) false c q off cuts
  obtain ⟨F, rfl⟩ := Padding.stock_surjective D J
  refine ⟨F, (D.feasible c F).1 jv, ?_⟩
  rw [D.values] at lower
  simpa [Fintype.sum_sum_type,q] using lower

/-- The cut formula includes attainment for all nonnegative integer capacities;
the real flow conclusion requires no Euler promise. -/
theorem oneColourCutMinMax (hr : 0 < r) (G : Network r 0) (c : Fin G.nE → ℕ) :
    ∃ F : Packing G, Valid c F ∧ 2 * mass F = ∑ t, (singletonCut G c t : ℝ) ∧
      ∀ H : Packing G, Valid c H → mass H ≤ mass F := by
  obtain ⟨J, jv, lower⟩ := attaining_stock hr G c
  let S := HiraiPaths.includeStock J
  have nn : ∀ a ∈ S, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact jv.1 x hx
  have fv : Valid c (HiraiPaths.project S) :=
    ⟨HiraiPaths.project_weights _ _ nn,fun e => (HiraiPaths.project_load S nn e).trans
      ((HiraiPaths.include_load J e).le.trans (jv.2 e))⟩
  have val : 2 * mass (HiraiPaths.project S) = value J := by
    rw [HiraiPaths.project_mass,← one_colour_value,HiraiPaths.include_value]
  have eq := (two_mass_le_isolatingSum fv).antisymm (lower.trans_eq val.symm)
  refine ⟨_,fv,eq,fun H hh => ?_⟩
  linarith [two_mass_le_isolatingSum hh]

end Multiflow.DoubleClique.SameColourPacking
