import Multiflow.Existence.Splitting.MetricThreeSplit

namespace Multiflow.MetricThreeSplit
open DoubleClique DoubleClique.HiraiPaths DoubleClique.Island
open CenterSplit (Ports)
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m}

private def rerouted (P : Ports G) (k : Fin 3) (l : Fin G.nE → ℝ) : Fin (child P k).nE → ℝ :=
  Fin.addCases l (fun s => l (P.edge (chords k s).1) + l (P.edge (chords k s).2))

private theorem rerouted_feasible (P : Ports G) (R : Reward (Terminal n m)) (k : Fin 3)
    {l : Fin G.nE → ℝ} (ad : PriceFeasible R.pay G l) :
    PriceFeasible R.pay (child P k) (rerouted P k l) := by
  obtain ⟨d,_,_,base,pin,lip,_,_⟩ := exists_terminal_distances R ad
  have edge (t : Terminal n m) (e : Fin G.nE) (u v : Fin G.nV) (inc : G.Joins e u v) :
      d t v - d t u ≤ l e := by
    have h := abs_le.mp (lip t e)
    rcases inc with eq | eq <;> rw [eq] at h
    · linarith only [h.1]
    · exact h.2
  constructor
  · intro e
    refine Fin.addCases (fun e => ?_) (fun s => ?_) e
    · simpa only [rerouted,Fin.addCases_left] using ad.1 e
    · simpa only [rerouted,Fin.addCases_right] using add_nonneg (ad.1 (P.edge (chords k s).1)) (ad.1 (P.edge (chords k s).2))
  · intro p
    have childEdge (t : Terminal n m) (e : Fin (child P k).nE) (u v : Fin G.nV)
        (inc : (child P k).Joins e u v) : d t v-d t u ≤ rerouted P k l e := by
      revert inc
      refine Fin.addCases (fun e inc => ?_) (fun s inc => ?_) e
      · simp only [rerouted,Fin.addCases_left]
        apply edge t e u v
        simpa only [Network.Joins,child,Fin.addCases_left] using inc
      · have dir (i j : Fin 4) := add_le_add (edge t _ _ _ (P.joins i).symm) (edge t _ _ _ (P.joins j))
        simp only [Network.Joins,child,Fin.addCases_right,Prod.mk.injEq] at inc
        simp only [rerouted,Fin.addCases_right]
        rcases inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · linarith only [dir (chords k s).1 (chords k s).2]
        · linarith only [dir (chords k s).2 (chords k s).1]
    have h := potential_bound (G:=child P k) (rerouted P k l) (d p.src) (childEdge p.src) p.steps p.walksTo
    change d p.src (G.terminal p.dst) - d p.src (G.terminal p.src) ≤ _ at h
    rw [base,sub_zero] at h
    rw [length_eq]
    exact (pin p.src p.dst).trans h

private theorem rerouted_cost (P : Ports G) (k : Fin 3) (C l : Fin G.nE → ℝ) (b : ℝ)
    (distinct : Function.Injective P.edge) (same : ∀ i, C (P.edge i) = b) :
    ∑ e, rerouted P k l e * capacity P k C b e = ∑ e, l e * C e := by
  classical
  let ports := Finset.univ.image P.edge
  have mem (e) : e∈ports ↔ e ∈ Set.range P.edge := by simp [ports]
  have armSum : ∑ e ∈ ports, l e * C e = ∑ i : Fin 4, l (P.edge i) * b := by
    rw [Finset.sum_image (fun _ _ _ _ eq => distinct eq)]
    simp only [same]
  change (∑ e : Fin (G.nE+2), _) = _
  rw [Fin.sum_univ_add]
  conv_rhs => rw [←Finset.sum_sdiff (Finset.subset_univ ports),armSum]
  apply congrArg₂ (·+·)
  · have diff : Finset.univ \ ports = Finset.univ.filter (fun e => e ∉ ports) := by ext x; simp
    rw [diff]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ ports
    · simp only [rerouted,capacity,Fin.addCases_left,if_pos ((mem e).mp h),h,not_true_eq_false,if_false,mul_zero]
    · have no := mt (mem e).mpr h
      simp only [rerouted,capacity,Fin.addCases_left,if_neg no,h,not_false_eq_true,if_true]
  · rw [Fin.sum_univ_two,Fin.sum_univ_four]
    fin_cases k <;> simp [rerouted,capacity,Fin.addCases_right,chords] <;> ring

/-- Every individual loss in the three-split inequality is nonnegative.
The dual length assigned to a shortcut is the sum on its two old arms. -/
theorem split_loss_nonnegative (P : Ports G) (distinct : Function.Injective P.edge)
    (R : Reward (Terminal n m)) (C : Fin G.nE → ℝ) (nonnegative : ∀ e, 0 ≤ C e)
    (b : ℝ) (equalArms : ∀ i, C (P.edge i) = b) (k : Fin 3) :
    0 ≤ optimum R G C - optimum R (child P k) (capacity P k C b) := by
  have b0 := (nonnegative (P.edge 0)).trans_eq (equalArms 0)
  obtain ⟨_,l,_,ad,_,parent⟩ := optimum_attained R C nonnegative
  obtain ⟨F,_,valid,_,childValue,_⟩ := optimum_attained R _ (capacity_nonneg P k C b nonnegative b0)
  have bound := weak_duality F valid (rerouted_feasible P R k ad)
  rw [rerouted_cost P k C l b distinct equalArms,← parent,childValue] at bound
  exact sub_nonneg.mpr bound

end
end Multiflow.MetricThreeSplit
