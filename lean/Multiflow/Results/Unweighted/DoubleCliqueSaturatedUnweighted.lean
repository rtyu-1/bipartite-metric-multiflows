import Multiflow.Results.Fractionality.DoubleCliqueExact
import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

/-! Transfer on instances whose maximum unrestricted terminal-path mass can
be attained by same-clique paths. The certificate is a real multiflow.
It carries no denominator hypothesis, and paths may visit interior terminals. -/
namespace Multiflow.DoubleClique.HiraiPaths

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

open private smoothValue from Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
open private sum_terminalLoad from Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

noncomputable def totalMass (F : Paths G) : ℝ := (F.map Prod.snd).sum

private theorem dist_eq {s t : Terminal n m} (h : s ≠ t) : dist s t = 1 + commodity s t := by
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have ne : i ≠ j := fun eq => h (congrArg Sum.inl eq)
      simp [commodity,dist,ne]
    | inr j => rfl
  | inr i =>
    cases t with
    | inl j => rfl
    | inr j =>
      have ne : i ≠ j := fun eq => h (congrArg Sum.inr eq)
      simp [commodity,dist,ne]

/-- A same-clique row earns an extra unit above the unit paid to every path. -/
theorem weighted_eq_mass_add_indicator (F : Paths G) :
    pathValue dist F = totalMass F + pathValue commodity F := by
  induction F with
  | nil => simp [pathValue,totalMass]
  | cons a F ih =>
    change (dist a.1.src a.1.dst : ℝ)*a.2 + pathValue dist F =
      (a.2 + totalMass F) + ((commodity a.1.src a.1.dst : ℝ)*a.2 + pathValue commodity F)
    rw [dist_eq a.1.distinct,ih]
    push_cast
    ring

private theorem indicator_le_total (F : Paths G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    pathValue commodity F ≤ totalMass F := by
  induction F with
  | nil => exact le_rfl
  | cons a F ih =>
    apply add_le_add _ (ih (fun b hb => nn b (List.mem_cons_of_mem _ hb)))
    change (commodity a.1.src a.1.dst : ℝ)*a.2 ≤ a.2
    unfold commodity
    split <;> simp [nn a List.mem_cons_self]

/-- A feasible real packing earns as much indicator reward as the total
mass of any feasible unrestricted terminal-path flow. -/
def SameAttainsTotal (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∃ W : Paths G, Valid c W ∧ ∀ H : Paths G, Valid c H → totalMass H ≤ pathValue commodity W

/-- A weighted optimum on the k-grid yields an unweighted optimum on the
same grid whenever a real same-clique packing attains the total-mass optimum. -/
theorem gridMaximum_of_attainsTotal (hn : 0 < n) (hm : 0 < m) {k : ℕ}
    (attains : SameAttainsTotal G c) (weighted : GridOpt G c k) :
    SameColourPacking.GridMaximum G c k := by
  obtain ⟨W, wv, cap⟩ := attains
  obtain ⟨F, ⟨fv, best⟩, grid⟩ := smoothGrid_of_gridOpt hn hm weighted
  apply gridMaximum_of_indicator
  refine ⟨F, fv, ?_, grid⟩
  intro H hv
  have winning := best W wv
  rw [smoothValue hn hm,smoothValue hn hm,weighted_eq_mass_add_indicator,
    weighted_eq_mass_add_indicator] at winning
  linarith [cap H hv, cap F fv, indicator_le_total W wv.1, indicator_le_total H hv.1]

private theorem pieces_nonempty (p : Path G) : (cut p).val ≠ [] := by
  intro nil
  have parts := (cut p).property.1
  rw [nil] at parts
  have walk := p.walksTo
  have empty : p.steps = [] := parts.symm
  rw [empty] at walk
  exact p.distinct (G.terminal_injective walk)

private theorem cut_mass (F : Paths G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    totalMass F ≤ ((cutStock F).map Prod.snd).sum := by
  induction F with
  | nil => exact le_rfl
  | cons a F ih =>
    have pieces := pieces_nonempty a.1
    have head : a.2 ≤ (((cut a.1).val.map fun r => (r,a.2)).map Prod.snd).sum := by
      cases eq : (cut a.1).val with
      | nil => exact (pieces eq).elim
      | cons r rs =>
        simp only [List.map_cons,List.sum_cons]
        apply le_add_of_nonneg_right
        apply List.sum_nonneg
        intro x hx
        obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact nn a List.mem_cons_self
    have tail := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
    simpa only [cutStock,List.flatMap_cons,List.map_append,List.sum_append,totalMass,
      List.map_cons,List.sum_cons] using add_le_add head tail

/-- Counting terminal incidences bounds twice the mass even when a path
visits further terminals. Cutting there can only add path records. -/
theorem twice_total_le_terminalCeiling {F : Paths G} (valid : Valid c F) :
    2 * totalMass F ≤ terminalCeiling G c := by
  have h := cutStock_valid valid
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun t _ => terminalLoad_le h t)
  rw [sum_terminalLoad] at upper
  exact le_trans (mul_le_mul_of_nonneg_left (cut_mass F valid.1) (by norm_num)) upper

/-- A full terminal-degree witness is enough for an unrestricted unweighted
half-grid optimum, without a literature transfer on this instance. -/
theorem half_of_terminalCeiling (hn : 3 ≤ n) (hm : 3 ≤ m) (eu : InnerEuler G c)
    (full : ∃ W : Paths G, Valid c W ∧ 2 * pathValue commodity W = terminalCeiling G c) :
    SameColourPacking.GridMaximum G c 2 := by
  obtain ⟨W, wv, eq⟩ := full
  apply gridMaximum_of_attainsTotal (by omega) (by omega) (k := 2)
  · refine ⟨W, wv, fun H hv => ?_⟩
    linarith [twice_total_le_terminalCeiling hv]
  · have row : denominators n m = (2,4) := by
      simp [denominators, show ¬ n+m ≤ 3 by omega, show ¬ min n m ≤ 2 by omega]
    have half := (exact_spectrum n m (by omega) (by omega)).1.1.2
    rw [row] at half
    exact half G c eu

end Multiflow.DoubleClique.HiraiPaths
