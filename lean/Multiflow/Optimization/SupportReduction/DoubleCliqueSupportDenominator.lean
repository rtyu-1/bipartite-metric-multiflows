import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGInteger
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Uniform denominators for a basic solution in physical columns. -/
namespace Multiflow.DoubleClique.SupportExactness
open Matrix Finset

private def product (base : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => product base k * (k+1) * base

private theorem product_value (base k : ℕ) : product base k = k.factorial * base^k := by
  induction k with
  | zero => simp [product]
  | succ k ih => rw [product,ih,Nat.factorial_succ,pow_succ]; ring

/-- A single amplification suffices for every independent support of at most
`E` physical columns whose entries lie between zero and two. -/
def precision (E : ℕ) := product (4*E+1) E

theorem precision_eq (E : ℕ) : precision E = E.factorial * (4*E+1)^E :=
  product_value _ _

theorem precision_pos (E : ℕ) : 0 < precision E := by
  rw [precision_eq]
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)

/-- The Gram adjugate supplies one bounded integer denominator for every
coefficient. Neither the target size nor the number of candidate rays enters
this bound. -/
theorem basic_denominator_of_bound {E r : ℕ} (M : ℕ) (A : Matrix (Fin E) (Fin r) ℤ)
    (c : Fin E → ℤ) (x : Fin r → ℚ) (small : ∀ i j, |A i j| ≤ M)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col)
    (rep : (A.map (Int.castRingHom ℚ)).mulVec x = (Int.castRingHom ℚ) ∘ c) :
    ∃ D : ℕ, 0 < D ∧ D ≤ E.factorial*(E*M^2+1)^E ∧ ∀ j, ∃ t : ℤ, x j * D = t := by
  let f := Int.castRingHom ℚ
  let B := A.map f
  let H := A.transpose * A
  let T := H.map f
  have gram : T = B.transpose * B := Matrix.ext fun i j =>
    f.map_matrix_mul A.transpose A i j
  have hinj : Function.Injective T.mulVec := by
    change Function.Injective T.mulVecLin
    rw [← LinearMap.ker_eq_bot,gram, Matrix.ker_mulVecLin_transpose_mul_self,
      LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr ind
  have unit := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have nz : H.det ≠ 0 := by
    intro h
    have nz' := (T.isUnit_iff_isUnit_det.mp unit).ne_zero
    apply nz'
    change (H.map f).det = 0
    exact (Int.cast_det (R:=ℚ) H).symm.trans (by rw [h,Int.cast_zero])
  have size : r ≤ E := by
    simpa using ind.fintype_card_le_finrank
  have height (i j : Fin r) : |H i j| ≤ (E:ℤ)*M^2+1 := by
    have per (e : Fin E) : |A e i * A e j| ≤ (M:ℤ)^2 := by
      rw [abs_mul]
      exact (mul_le_mul (small e i) (small e j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (pow_two _).symm
    exact (Multiflow.AlgorithmArithmeticCG.boundSum _ _ per).trans (by linarith)
  have bound := Multiflow.AlgorithmArithmeticCG.det_height H ((E:ℤ)*M^2+1) height
  have hn : H.det.natAbs ≤ r.factorial*(E*M^2+1)^r := by
    exact_mod_cast (show (H.det.natAbs:ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ bound)
  refine ⟨H.det.natAbs,Int.natAbs_pos.mpr nz,hn.trans (Nat.mul_le_mul
    (Nat.factorial_le size) (Nat.pow_le_pow_right (by omega) size)),?_⟩
  let b := A.transpose.mulVec c
  let z := H.adjugate.mulVec b
  have rhs : T.mulVec x = f ∘ b := by
    rw [gram,←Matrix.mulVec_mulVec,rep]
    exact funext fun i => (f.map_mulVec A.transpose c i).symm
  have applied := congrArg (H.adjugate.map f).mulVec rhs
  have left : H.adjugate.map f * T = (H.adjugate*H).map f :=
    Matrix.ext fun i j => (f.map_matrix_mul H.adjugate H i j).symm
  rw [Matrix.mulVec_mulVec,left,Matrix.adjugate_mul] at applied
  intro j
  have cell := congrFun applied j
  have id : ((H.det • (1 : Matrix (Fin r) (Fin r) ℤ)).map f) =
      f H.det • (1 : Matrix (Fin r) (Fin r) ℚ) := by
    ext i k
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases h : i=k <;> simp [h]
  rw [id,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at cell
  have integer : f H.det * x j = f (z j) := cell.trans (f.map_mulVec H.adjugate b j).symm
  by_cases hp : 0 ≤ H.det
  · refine ⟨z j,?_⟩
    have v := Int.natCast_natAbs H.det
    rw [abs_of_nonneg hp] at v
    change (H.det.natAbs:ℤ) = H.det at v
    rw [← Int.cast_natCast (R:=ℚ),v,mul_comm]
    exact integer
  · refine ⟨-z j,?_⟩
    have v := Int.natCast_natAbs H.det
    rw [abs_of_neg (lt_of_not_ge hp)] at v
    rw [← Int.cast_natCast (R:=ℚ),v,Int.cast_neg,Int.cast_neg,mul_neg,mul_comm]
    exact congrArg Neg.neg integer

/-- Specialization to path incidence and doubled slack columns. -/
theorem basic_denominator {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ)
    (c : Fin E → ℤ) (x : Fin r → ℚ) (small : ∀ i j, |A i j| ≤ 2)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col)
    (rep : (A.map (Int.castRingHom ℚ)).mulVec x = (Int.castRingHom ℚ) ∘ c) :
    ∃ D : ℕ, 0 < D ∧ D ≤ precision E ∧ ∀ j, ∃ t : ℤ, x j * D = t := by
  rw [precision_eq]
  simpa only [show (2:ℕ)^2=4 by decide,Nat.mul_comm E 4] using
    basic_denominator_of_bound 2 A c x (by exact_mod_cast small) ind rep

end Multiflow.DoubleClique.SupportExactness
