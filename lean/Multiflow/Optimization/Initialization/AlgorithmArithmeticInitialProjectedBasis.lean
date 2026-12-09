import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialGenericAffine

/-! Select independent original columns after deleting coordinates of a
direction space. Eliminating the projected matrix in coefficient space
identifies both a basis of its kernel and the complementary pivot columns,
without assuming that the coordinate projection preserves rank. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis
open Matrix Finset Projection
variable {n k r p : Nat}

structure Result (B : Columns (Fin n) r) (keep : Fin k ↪ Fin n) where
  rank : Nat
  selected : Fin rank ↪ Fin r
  directions : Columns (Fin k) rank
  entry : ∀ i j, directions i j = B (keep i) (selected j)
  independent : Projection.independent directions
  spans : ∀ w, (∃ z : Vec r, (fun i => (B *ᵥ z) (keep i)) = w) ↔
    ∃ z, directions *ᵥ z = w

private def expand (indices : Fin p ↪ Fin r) (v : Vec p) : Vec r :=
  fun j => ∑ i, if indices i = j then v i else 0

private theorem expand_at (indices : Fin p ↪ Fin r) (v : Vec p) (i : Fin p) :
    expand indices v (indices i) = v i := by
  simp [expand,indices.injective.eq_iff]

private theorem expand_off (indices : Fin p ↪ Fin r) (v : Vec p) (j : Fin r)
    (off : ∀ i, indices i ≠ j) : expand indices v j = 0 := by simp [expand,off]

private theorem expand_apply (C : Columns (Fin k) r) (indices : Fin p ↪ Fin r) (v : Vec p) :
    C *ᵥ expand indices v = (fun i j => C i (indices j) : Columns (Fin k) p) *ᵥ v := by
  funext i
  simp only [mulVec,dotProduct,expand,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

/-- Form the projected coefficient table, eliminate its rows, and keep the
columns whose kernel table rows vanish. All nonvanishing rows give relations
with distinct unit coordinates, so they are exactly the columns one can omit.
The scalar count includes the dense elimination and a full zero-row scan.
Copying graph indices and reading stored coefficients are free. -/
def selectWork (B : Columns (Fin n) r) (keep : Fin k ↪ Fin n) :
    AlgorithmArithmeticCG.Work (Result B keep) := by
  let cells := Vector.ofFn fun i => Vector.ofFn (B (keep i))
  let C : Columns (Fin k) r := fun i j => cells[i.val][j.val]
  let rows := List.ofFn C
  let red := SupportElimination.tableWork rows
  let T := red.value
  let pivot := univ.filter fun i => ∀ j, T i j = 0
  let e := pivot.orderIsoOfFin rfl
  let slots := Vector.ofFn fun i => (e i).val
  let ix : Fin pivot.card ↪ Fin r := ⟨fun i => slots[i.val],by
    simpa only [slots,Vector.getElem_ofFn] using (Subtype.val_injective.comp e.injective)⟩
  let D : Columns (Fin k) pivot.card := fun i j => C i (ix j)
  have belongs (i : Fin pivot.card) : ix i ∈ pivot := by
    change slots[i.val] ∈ pivot
    simpa only [slots,Vector.getElem_ofFn] using (e i).property
  have hit {j : Fin r} (h : j ∈ pivot) : ∃ i, ix i = j := by
    refine ⟨e.symm ⟨j,h⟩,?_⟩
    change slots[(e.symm ⟨j,h⟩).val] = j
    simpa only [slots,Vector.getElem_ofFn] using congrArg Subtype.val (e.apply_symm_apply ⟨j,h⟩)
  have nu (j : Fin r) (h : j ∉ pivot) : Nonzero (T j) := by
    by_contra non
    apply h
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_contra ne
    exact non ⟨i,ne⟩
  have original (z : Vec r) : C *ᵥ z = fun i => (B *ᵥ z) (keep i) := by
    funext i
    simp [C,cells,Matrix.mulVec,dotProduct]
  have fixed (v : Vec r) (eq : C *ᵥ v = 0) : v ᵥ* T = v := by
    apply SupportElimination.table_fixes
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (dotProduct_comm _ _).trans (congrFun eq i)
  refine ⟨⟨pivot.card,ix,D,?_,?_,?_⟩,red.ops + r^2⟩
  · intro i j
    simp [D,C,cells]
  · intro z hz
    let v := expand ix z
    have ker : C *ᵥ v = 0 := (expand_apply C ix z).trans hz
    have zT : v ᵥ* T = 0 := by
      funext j
      change (∑ i, v i * T i j) = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases pi : i ∈ pivot
      · exact mul_eq_zero_of_right _ ((mem_filter.mp pi).2 j)
      · have outside := expand_off ix z i (fun l eq => pi (eq ▸ belongs l))
        exact mul_eq_zero_of_left outside _
    have zero : v = 0 := (fixed v ker).symm.trans zT
    funext i
    exact (expand_at ix z i).symm.trans (congrFun zero (ix i))
  · intro w
    constructor
    · rintro ⟨z,eq⟩
      let residual := z - z ᵥ* T
      have off (j : Fin r) (h : j ∉ pivot) : residual j = 0 := by
        have unit := SupportElimination.table_survivor_column rows j (nu j h)
        change z j - (∑ i, z i * T i j) = 0
        simp only [show ∀ i, T i j = if i = j then 1 else 0 from unit,mul_ite,mul_one,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,if_true,sub_self]
      let u := fun i => residual (ix i)
      have reconstructed : expand ix u = residual := by
        funext j
        by_cases h : j ∈ pivot
        · obtain ⟨i,rfl⟩ := hit h
          exact expand_at ix u i
        · rw [off j h]
          exact expand_off ix u j (fun l eq => h (eq ▸ belongs l))
      have zero : C *ᵥ (z ᵥ* T) = 0 := by
        funext i
        change C i ⬝ᵥ (z ᵥ* T) = 0
        rw [dotProduct_comm,←dotProduct_mulVec]
        have tk : T *ᵥ C i = 0 := funext fun j =>
          SupportElimination.table_kills rows (C i) (List.mem_ofFn.mpr ⟨i,rfl⟩) j
        rw [tk,dotProduct_zero]
      refine ⟨u,?_⟩
      change (fun i j => C i (ix j) : Columns (Fin k) pivot.card) *ᵥ u = w
      rw [←expand_apply C ix u,reconstructed]
      change C *ᵥ (z - z ᵥ* T) = w
      rw [mulVec_sub,zero,sub_zero,original,eq]
    · rintro ⟨z,eq⟩
      exact ⟨expand ix z,(original _).symm.trans ((expand_apply C ix z).trans eq)⟩

theorem selectWork_le (B : Columns (Fin n) r) (keep : Fin k ↪ Fin n) :
    (selectWork B keep).ops ≤ k * (4*r^2+2*r+1) + r^2 := by
  let cells := Vector.ofFn fun i => Vector.ofFn (B (keep i))
  let C : Columns (Fin k) r := fun i j => cells[i.val][j.val]
  change (SupportElimination.tableWork (List.ofFn C)).ops + r^2 ≤ _
  simpa only [List.length_ofFn] using Nat.add_le_add_right
    (SupportElimination.tableWork_le (List.ofFn C)) (r^2)

theorem Result.rank_le (B : Columns (Fin n) r) (keep : Fin k ↪ Fin n) (out : Result B keep) :
    out.rank ≤ min k r := by
  refine le_min (Projection.rank_le out.independent) ?_
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective out.selected out.selected.injective

end Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis
