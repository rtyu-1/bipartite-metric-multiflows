import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialDependence
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Exact affine preprocessing on any finite rational row system. A homogeneous
elimination on [A | -b] extracts an affine point by normalizing a row with
nonzero last coordinate, while a second elimination on A gives a kernel basis.
The consistency witness is used only to rule out failure of the last-coordinate
scan. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical.GenericAffine
open Matrix Projection
variable {r n : Nat}

structure RowBasis (rows : List (Vec n)) where
  rank : Nat
  directions : Columns (Fin n) rank
  independent : Projection.independent directions
  spans : ∀ w, (∀ a ∈ rows, w ⬝ᵥ a = 0) ↔ ∃ z, directions *ᵥ z = w

/-- Nonzero row slots of the elimination projector give independent kernel
directions and span the full kernel. -/
def basisFromRows (rows : List (Vec n)) : AlgorithmArithmeticCG.Work (RowBasis rows) := by
  let red := SupportElimination.tableWork rows
  let T := red.value
  let live := Finset.univ.filter fun i => ∃ j, T i j ≠ 0
  let e := live.orderIsoOfFin rfl
  let ix := fun i : Fin live.card => (e i).val
  let C : Columns (Fin n) live.card := fun i j => T (ix j) i
  have unit (j : Fin live.card) (i : Fin n) : T i (ix j) = if i = ix j then 1 else 0 :=
    SupportElimination.table_survivor_column rows (ix j) (Finset.mem_filter.mp (e j).property).2 i
  refine ⟨⟨_, C, ?_, ?_⟩, red.ops + n^2⟩
  · intro z hz
    funext j
    have atSlot := congrFun hz (ix j)
    change ∑ k, T (ix k) (ix j) * z k = 0 at atSlot
    have inj : Function.Injective ix := Subtype.val_injective.comp e.injective
    simpa only [unit,inj.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] using atSlot
  · intro w
    constructor
    · intro hw
      change w ∈ LinearMap.range C.mulVecLin
      rw [Matrix.range_mulVecLin]
      have fix : w ᵥ* T = w := SupportElimination.table_fixes rows w hw
      rw [←fix, Matrix.vecMul_eq_sum]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      by_cases hi : i ∈ live
      · apply Submodule.subset_span
        refine ⟨e.symm ⟨i, hi⟩, ?_⟩
        have slot : ix (e.symm ⟨i,hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply _)
        change T (ix (e.symm ⟨i,hi⟩)) = T i
        rw [slot]
      · have zero : T i = 0 := by
          funext j
          by_contra hn
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hn⟩)
        rw [zero]
        exact Submodule.zero_mem _
    · rintro ⟨z, rfl⟩
      intro a ha
      have zero : a ᵥ* C = 0 := by
        funext j
        exact (dotProduct_comm a (T (ix j))).trans
          (SupportElimination.table_kills rows a ha _)
      rw [dotProduct_comm, dotProduct_mulVec, zero, zero_dotProduct]


theorem basisFromRows_le (rows : List (Vec n)) :
    (basisFromRows rows).ops ≤ rows.length * (4*n^2 + 2*n + 1) + n^2 :=
  Nat.add_le_add_right (SupportElimination.tableWork_le rows) _

private def storedHomogeneous (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r) :
    List (Vector ℚ (n+1)) :=
  List.ofFn fun i => Vector.ofFn (Fin.snoc (A i) (-b i))

private def homogeneous (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r) : List (Vec (n+1)) :=
  (storedHomogeneous A b).map fun row j => row[j.val]

private theorem homogeneous_eq (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r) :
    homogeneous A b = List.ofFn (fun i => Fin.snoc (A i) (-b i)) := by
  simp [homogeneous,storedHomogeneous,List.map_ofFn,Function.comp_def]

private theorem dot_homogeneous (v : Vec (n+1)) (u : Vec n) (b : ℚ) :
    v ⬝ᵥ Fin.snoc u (-b) = (fun i : Fin n => v i.castSucc) ⬝ᵥ u - v (Fin.last n) * b := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,mul_neg,sub_eq_add_neg]

private theorem last_exists (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r)
    (consistent : ∃ x, ∀ i, x ⬝ᵥ A i = b i) :
    ∃ i, SupportElimination.table (homogeneous A b) i (Fin.last n) ≠ 0 := by
  obtain ⟨x,hx⟩ := consistent
  let v : Vec (n+1) := Fin.snoc x 1
  have ker (a) (ha : a ∈ homogeneous A b) : v ⬝ᵥ a = 0 := by
    rw [homogeneous_eq] at ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    simp only [dot_homogeneous,v,Fin.snoc_castSucc,Fin.snoc_last,one_mul,hx,sub_self]
  have fixed := congrFun (SupportElimination.table_fixes _ v ker) (Fin.last n)
  by_contra! null
  change (∑ i, v i * SupportElimination.table (homogeneous A b) i (Fin.last n)) = v (Fin.last n) at fixed
  simp [null,v] at fixed

/-- One eliminator row in the augmented homogeneous kernel, divided by its
nonzero last entry, satisfies all original equations. -/
private def affinePoint (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r)
    (consistent : ∃ x, ∀ i, x ⬝ᵥ A i = b i)
    (T : SupportElimination.Table (n+1)) (hT : T = SupportElimination.table (homogeneous A b)) :
    { x : Vec n // ∀ i, x ⬝ᵥ A i = b i } := by
  let last := Fin.last n
  match found : (List.finRange (n+1)).find? (fun i => decide (T i last ≠ 0)) with
  | none =>
    exfalso
    obtain ⟨j,hj⟩ := last_exists A b consistent
    exact (List.find?_eq_none.mp found j (by simp)) (decide_eq_true (hT.symm ▸ hj))
  | some j =>
    let inv := (T j last)⁻¹
    let point := Vector.ofFn fun i : Fin n => inv * T j i.castSucc
    have hn : T j last ≠ 0 :=
      of_decide_eq_true (List.find?_some (p := fun i => decide (T i last ≠ 0)) found)
    refine ⟨fun i => point[i.val],?_⟩
    intro k
    have ha : Fin.snoc (A k) (-b k) ∈ homogeneous A b := by
      rw [homogeneous_eq]; exact List.mem_ofFn.mpr ⟨k,rfl⟩
    have eq := SupportElimination.table_kills (homogeneous A b) _ ha j
    rw [←hT] at eq
    rw [dot_homogeneous,sub_eq_zero] at eq
    have val : (fun i : Fin n => point[i.val]) = inv • (fun i : Fin n => T j i.castSucc) := by
      funext i
      simp [point,Pi.smul_apply]
    rw [val,smul_dotProduct,eq,smul_eq_mul,←mul_assoc]
    change ((T j last)⁻¹ * T j last) * b k = b k
    rw [inv_mul_cancel₀ hn,one_mul]

structure SolverData (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r) where
  anchor : Vec n
  affine : ∀ i, anchor ⬝ᵥ A i = b i
  rank : Nat
  directions : Columns (Fin n) rank
  independent : Projection.independent directions
  spans : ∀ w, (∀ i, w ⬝ᵥ A i = 0) ↔ ∃ z, directions *ᵥ z = w

/-- Charge one negation per augmented row, the two row eliminations,
the final-coordinate scan and normalization, and the surviving-row scan
for the kernel basis. Input matrix and RHS entries are stored scalars. -/
def ofConsistentWork (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r)
    (consistent : ∃ x, ∀ i, x ⬝ᵥ A i = b i) : AlgorithmArithmeticCG.Work (SolverData A b) := by
  let augmented := SupportElimination.tableWork (homogeneous A b)
  let pt := affinePoint A b consistent augmented.value rfl
  let K := basisFromRows (List.ofFn A)
  refine ⟨⟨pt.val,pt.property,K.value.rank,K.value.directions,K.value.independent,?_⟩,
    r + augmented.ops + (n+1) + 1 + n + K.ops⟩
  intro w
  rw [←K.value.spans]
  constructor
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i
  · intro h i
    exact h (A i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

def ofConsistent (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r)
    (consistent : ∃ x, ∀ i, x ⬝ᵥ A i = b i) : SolverData A b :=
  (ofConsistentWork A b consistent).value

theorem ofConsistentWork_le (A : Matrix (Fin r) (Fin n) ℚ) (b : Vec r)
    (consistent : ∃ x, ∀ i, x ⬝ᵥ A i = b i) :
    (ofConsistentWork A b consistent).ops ≤
      r + r*(4*(n+1)^2+2*(n+1)+1) + (n+1) + 1 + n + (r*(4*n^2+2*n+1)+n^2) := by
  have aug := SupportElimination.tableWork_le (homogeneous A b)
  have ker := basisFromRows_le (List.ofFn A)
  simp only [homogeneous_eq,List.length_ofFn] at aug
  simp only [List.length_ofFn] at ker
  change r + (SupportElimination.tableWork (homogeneous A b)).ops + _ + _ + _ + _ ≤ _
  gcongr
  · simpa only [homogeneous_eq] using aug

end Multiflow.AlgorithmArithmetic.InitialBox.Physical.GenericAffine
