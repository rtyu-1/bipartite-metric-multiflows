import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialCircuit
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialTolerance
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGCorrect
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact projection of a boxed affine offset away from its direction
space. The Gram matrix and right-hand side are materialized before the
exact rational conjugate-gradient solve. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Projection
open Matrix Finset AlgorithmArithmeticCG
variable {ι : Type} [Fintype ι] {r n : Nat}

abbrev Columns (ι : Type) (r : Nat) := Matrix ι (Fin r) ℚ

def independent (A : Columns ι r) := ∀ x : Fin r → ℚ,A *ᵥ x=0 → x=0

private def gram (A : Columns ι r) := A.transpose*A

private theorem gram_pair (A : Columns ι r) (x y : Fin r → ℚ) :
    dotProduct x (gram A *ᵥ y)=dotProduct (A *ᵥ x) (A *ᵥ y) := by
  rw [gram,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

private theorem gram_spd (A : Columns ι r) (full : independent A) : SPD (gram A).mulVecLin := by
  constructor
  · intro x y
    change dotProduct (gram A *ᵥ x) y = dotProduct x (gram A *ᵥ y)
    rw [dotProduct_comm _ y,gram_pair,gram_pair,dotProduct_comm]
  · intro x hx
    change 0<dotProduct x (gram A *ᵥ x)
    rw [gram_pair]
    apply Finset.sum_pos'
    · intro i _
      exact mul_self_nonneg _
    · have some : ∃ i,(A *ᵥ x) i≠0 := by
        by_contra! all
        exact hx (full _ (funext all))
      obtain ⟨i,hi⟩ := some
      exact ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

abbrev Table (r : Nat) := Vector (Vector ℚ r) r

def gramTable (A : Columns ι r) : Table r :=
  Vector.ofFn fun i=>Vector.ofFn fun j=>gram A i j

def tableProduct (T : Table r) (x : AlgorithmArithmeticCG.Vec r) : Work (AlgorithmArithmeticCG.Vec r) :=
  ⟨Vector.ofFn (fun i : Fin r => ∑ j : Fin r,T[i.val][j.val]*x[j.val]),2*r*r⟩

private theorem model (A : Columns ι r) : Realizes (tableProduct (gramTable A)) (gram A).mulVecLin := by
  intro x
  funext i
  simp [tableProduct,gramTable,coordinates,Matrix.mulVec,dotProduct]

/-- Cost includes formation of the dense r×r Gram table, the r-entry RHS,
and the actual CG solve. It excludes evaluating the affine foot afterward. -/
def coefficients (A : Columns ι r) (a : ι → ℚ) : Work (AlgorithmArithmeticCG.Vec r) :=
  let table := gramTable A
  let rhs := Vector.ofFn (A.transpose *ᵥ a)
  let sol := solve (tableProduct table) rhs
  ⟨sol.value,2*Fintype.card ι*r*(r+1)+sol.ops⟩

/-- Store the affine residual with the solved rank supplied as a dimension.
Thus each row dot product enumerates that rank directly, even when it was
obtained by a data-dependent elimination. -/
def residualRows (D : Columns (Fin n) r) (a : InitialBox.Vec n) (c : AlgorithmArithmeticCG.Vec r) :
    Vector ℚ n :=
  Vector.ofFn (a - D *ᵥ coordinates c)

def foot (A : Columns ι r) (a : ι → ℚ) : ι → ℚ :=
  a-A *ᵥ coordinates (coefficients A a).value

theorem coefficients_ops (A : Columns ι r) (a : ι → ℚ) :
    (coefficients A a).ops ≤ 2*Fintype.card ι*r*(r+1)+2*r+r*(2*r*r+10*r+3) := by
  have cost (x : AlgorithmArithmeticCG.Vec r) : (tableProduct (gramTable A) x).ops≤2*r*r := le_rfl
  simpa only [coefficients,Nat.add_assoc] using
    Nat.add_le_add_left (solve_within _ cost (Vector.ofFn (A.transpose *ᵥ a))) (2*Fintype.card ι*r*(r+1))

theorem normal_eq (A : Columns ι r) (full : independent A) (a : ι → ℚ) :
    A.transpose *ᵥ foot A a = 0 := by
  have solved := solve_exact (tableProduct (gramTable A)) (gram A).mulVecLin (model A)
    (gram_spd A full) (Vector.ofFn (A.transpose *ᵥ a))
  have h : gram A *ᵥ coordinates (coefficients A a).value = A.transpose *ᵥ a := by
    calc
      _ = coordinates (Vector.ofFn (A.transpose *ᵥ a)) := solved
      _ = _ := by funext i;simp [coordinates]
  rw [foot,mulVec_sub,mulVec_mulVec,←gram,h,sub_self]

theorem orthogonal (A : Columns ι r) (full : independent A) (a : ι → ℚ) (x : Fin r→ℚ) :
    dotProduct (foot A a) (A *ᵥ x)=0 := by
  rw [dotProduct_mulVec,←mulVec_transpose,normal_eq A full,zero_dotProduct]

theorem foot_spec (A : Columns ι r) (full : independent A) (a : ι → ℚ) :
    PerpendicularFoot a (foot A a) := by
  change dotProduct (foot A a) (a-foot A a) = 0
  rw [show a-foot A a=A *ᵥ coordinates (coefficients A a).value by unfold foot;abel]
  exact orthogonal A full _ _

def lifted (d : Vec n) (R : ℚ) (B : Columns (Fin n) r) : Columns (Index d R) r :=
  fun j k=>copy d R (fun i=>B i k) j

theorem lifted_apply (d : Vec n) (R : ℚ) (B : Columns (Fin n) r) (x : Fin r→ℚ) :
    lifted d R B *ᵥ x=copy d R (B *ᵥ x) := by
  funext j
  rcases j with i|j
  · rfl
  · rcases j with i|i
    · simp [lifted,copy,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
    · rfl

theorem lifted_independent (d : Vec n) (R : ℚ) {B : Columns (Fin n) r} (full : independent B) :
    independent (lifted d R B) := by
  intro x hz
  apply full
  exact funext (fun i=>congrFun hz (.inl i))

theorem rank_le {B : Columns (Fin n) r} (full : independent B) : r≤n := by
  have inj : Function.Injective B.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    exact full
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

/-- The coefficient solve has cubic scalar cost in the original width
when its signed entries are supplied as matrix coordinates. -/
theorem cubic (d : Vec n) (R : ℚ) (B : Columns (Fin n) r) (full : independent B) :
    (coefficients (lifted d R B) (anchor d R)).ops ≤ 20*(n+1)^3 := by
  have rn := rank_le full
  have sizes := rows_le d R
  apply (coefficients_ops _ _).trans
  calc
    _ ≤ 2*(3*n)*n*(n+1)+2*n+n*(2*n*n+10*n+3) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3)]

/-- If the columns span W, this exact computed foot is orthogonal to its
entire auxiliary direction space and differs from the anchor by a direction. -/
theorem projected (W : Vec n → Prop) (d : Vec n) (R : ℚ) (B : Columns (Fin n) r) (full : independent B)
    (spans : ∀ w,W w ↔ ∃ x,B *ᵥ x=w) :
    let C := lifted d R B
    let a := anchor d R
    directions W d R (a-foot C a) ∧ ∀ z,directions W d R z → dotProduct (foot C a) z=0 := by
  let C := lifted d R B
  let a := anchor d R
  let x := coordinates (coefficients C a).value
  refine ⟨⟨B *ᵥ x,(spans _).mpr ⟨x,rfl⟩,?_⟩,?_⟩
  · change a-(a-C *ᵥ x)=copy d R (B *ᵥ x)
    rw [sub_sub_cancel,lifted_apply]
  · rintro z ⟨w,hw,rfl⟩
    obtain ⟨u,rfl⟩ := (spans _).mp hw
    rw [←lifted_apply]
    exact orthogonal C (lifted_independent _ _ full) _ _

end Multiflow.AlgorithmArithmetic.InitialBox.Projection
