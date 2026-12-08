import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGInteger
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Common denominator and integer numerators for a Galerkin solution in
any independent family of integral vectors. -/
namespace Multiflow.AlgorithmArithmeticCG
open Matrix Submodule

variable {d r : Nat}

def gram (M : ZMatrix d) (X : Fin r → ZVec d) : ZMatrix r :=
  fun i j => dotProduct (X i) (M.mulVec (X j))

def moments (u : ZVec d) (X : Fin r → ZVec d) : ZVec r :=
  fun i => dotProduct (X i) u

def numerator (M : ZMatrix d) (u : ZVec d) (X : Fin r → ZVec d) : ZVec d :=
  fun j => ∑ i, Matrix.cramer (gram M X) (moments u X) i * X i j

private theorem cast_inner (x y : ZVec d) :
    (dotProduct x y : ℤ) = dotProduct (castVec x) (castVec y) := by
  simp [dotProduct,castVec]

private theorem dot_sum (x : Space d) (f : Fin r → Space d) :
    dotProduct x (∑ i,f i)=∑ i,dotProduct x (f i) := by
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem cast_product (T : ZMatrix r) (v : ZVec r) :
    (T.map fun z=>(z:ℚ)).mulVec (castVec v)=castVec (T.mulVec v) := by
  funext i
  simp [mulVec,dotProduct,castVec,Matrix.map_apply]

/-- Integer Gram determinants give a common representation of every
coordinate, including the empty system at the initial iterate. -/
theorem cramer_representation (A : Operator d) (M : ZMatrix d) (model : IntegralModel A M)
    (pos : SPD A) (u : ZVec d) (X : Fin r → ZVec d)
    (li : LinearIndependent ℚ (fun i=>castVec (X i))) (x : Space d)
    (mem : x ∈ span ℚ (Set.range fun i=>castVec (X i)))
    (ortho : ∀ i,dotProduct (castVec u-A x) (castVec (X i))=0) :
    (gram M X).det≠0 ∧ ((gram M X).det : ℚ) • x=castVec (numerator M u X) := by
  classical
  let T := gram M X
  let Z := moments u X
  let Tq := T.map fun z=>(z:ℚ)
  let V := fun i=>castVec (X i)
  let combo := fun (c : Space r)=>∑ i,c i • V i
  have coeff (i j) : Tq i j=dotProduct (V i) (A (V j)) := by
    change ((dotProduct (X i) (M.mulVec (X j)) : ℤ) : ℚ)=_
    rw [show A (V j)=_ from model (X j)]
    apply cast_inner
  have mul (c : Space r) (i) : Tq.mulVec c i=dotProduct (V i) (A (combo c)) := by
    change (∑ j,Tq i j * c j)=dotProduct (V i) (A (∑ j,c j • V j))
    rw [map_sum]
    simp_rw [map_smul]
    rw [dot_sum]
    simp only [dotProduct_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff i j,mul_comm]
  have inj : Function.Injective Tq.mulVec := by
    intro c e eq
    have ker : Tq.mulVec (c-e)=0 := by rw [mulVec_sub,eq,sub_self]
    have yz : combo (c-e)=0 := by
      apply Classical.byContradiction
      intro nz
      have p := pos.positive (combo (c-e)) nz
      have z (i) : dotProduct (V i) (A (combo (c-e)))=0 :=
        (mul _ _).symm.trans (congrFun ker i)
      have q : dotProduct (combo (c-e)) (A (combo (c-e)))=0 := by
        rw [dotProduct_comm]
        change dotProduct (A (combo (c-e))) (∑ i,(c-e) i • V i)=0
        rw [dot_sum]
        simp only [dotProduct_smul,smul_eq_mul]
        apply Finset.sum_eq_zero
        intro i _
        rw [dotProduct_comm,z,mul_zero]
      linarith
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp li (c-e) yz))
  have unit := (Matrix.isUnit_iff_isUnit_det Tq).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  have nonzero : T.det ≠ 0 := by
    intro z
    apply (isUnit_iff_ne_zero.mp unit)
    change (T.map fun z=>(z:ℚ)).det=0
    rw [←Int.cast_det,z,Int.cast_zero]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  change combo c=x at hc
  have rhs : Tq.mulVec c=castVec Z := by
    funext i
    rw [mul,hc,dotProduct_comm]
    have o := ortho i
    rw [sub_dotProduct,sub_eq_zero] at o
    rw [←o,dotProduct_comm]
    exact (cast_inner _ _).symm
  have coef : (T.det:ℚ) • c=castVec (Matrix.cramer T Z) := by
    apply inj
    rw [mulVec_smul,rhs]
    change _ = (T.map fun z=>(z:ℚ)).mulVec _
    rw [cast_product,Matrix.mulVec_cramer]
    funext i
    simp [castVec]
  refine ⟨nonzero,?_⟩
  rw [←hc]
  change (T.det:ℚ) • ∑ i,c i • V i=_
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,numerator,castVec,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun (s:ℚ)=>s * V i j) (congrFun coef i)

end Multiflow.AlgorithmArithmeticCG

