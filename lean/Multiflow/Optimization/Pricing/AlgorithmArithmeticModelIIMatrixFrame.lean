import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticCone
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGInteger
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorCertificate

/-! Construct the starting cone frame from a nonsingular integer ray matrix.
Compute the determinant and cofactors by elimination, store the scaled inverse,
and initialize every residue by the counted signed division routine. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
open AlgorithmArithmetic
open AlgorithmArithmeticCG (Work)
variable {p : Nat}

private def orientation (z : ℤ) : ℤ := if z < 0 then -1 else 1

private theorem orientation_unit (z : ℤ) : orientation z * orientation z = 1 := by
  unfold orientation
  split <;> decide

private theorem orientation_det (z : ℤ) : orientation z * z = (z.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  unfold orientation
  split <;> rename_i h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (le_of_not_gt h)]

private def residues (Z : Mat p) (d : Nat) :=
  Vector.ofFn (fun i : Fin p => Vector.ofFn (fun j : Fin p => signed (Z i j) d))

/-- Compute one determinant, all cofactors, and the canonical residue table.
The sign multiplication is charged once for each inverse entry. -/
def Frame.ofMatrixWork (A : Mat p) (nz : A.det ≠ 0) : Work (Frame p) := by
  let d := MinorDet.integer A
  let a := MinorDet.adjugate A
  let s := orientation d.value
  let values := squareValues (s • a.value)
  let Z : Mat p := squareRead values
  let T := residues Z d.value.natAbs
  let R : Mat p := fun i j => T[i][j].rem
  have eqd : d.value = A.det := MinorDet.integer_value _
  have det : s * A.det = (d.value.natAbs : ℤ) := by rw [← eqd]; exact orientation_det _
  have left : Z * A = (d.value.natAbs : ℤ) • 1 := by
    simp only [Z, values, squareRead_values, a, MinorDet.adjugate_value, Algebra.smul_mul_assoc,
      adjugate_mul, smul_smul, det]
  have right : A * Z = (d.value.natAbs : ℤ) • 1 := by
    simp only [Z, values, squareRead_values, a, MinorDet.adjugate_value, Algebra.mul_smul_comm,
      mul_adjugate, smul_smul, det]
  let f : Frame p := ⟨A,Z,R,d.value.natAbs, by
    rw [eqd]; exact Nat.pos_of_ne_zero (fun h => nz (Int.natAbs_eq_zero.mp h)),
    s, orientation_unit _, det, left, right, by
      intro i j
      simp [R,T,residues,signed_spec]⟩
  exact ⟨f, d.ops + a.ops + p*p + 3 + ∑ i : Fin p, ∑ j : Fin p, T[i][j].work⟩

def Frame.ofMatrix (A : Mat p) (nz : A.det ≠ 0) : Frame p := (Frame.ofMatrixWork A nz).value

@[simp] theorem Frame.ofMatrix_A (A : Mat p) (nz : A.det ≠ 0) : (Frame.ofMatrix A nz).A = A := rfl

@[simp] theorem Frame.ofMatrix_d (A : Mat p) (nz : A.det ≠ 0) :
    (Frame.ofMatrix A nz).d = A.det.natAbs := by
  change (MinorDet.integer A).value.natAbs = _
  rw [MinorDet.integer_value]

theorem Frame.ofMatrixWork_ops (A : Mat p) (nz : A.det ≠ 0) (k : Nat)
    (bound : ∀ i j, (A.adjugate i j).natAbs < 2^k) :
    (Frame.ofMatrixWork A nz).ops ≤ (p*p+1)*(3*p^3) + p*p + 3 + p*p*(14+6*k) := by
  let d := MinorDet.integer A
  let a := MinorDet.adjugate A
  let values := squareValues (orientation d.value • a.value)
  let Z : Mat p := squareRead values
  have size (i j : Fin p) : (Z i j).natAbs < 2^k := by
    simp only [Z,values,squareRead_values,a,MinorDet.adjugate_value,Matrix.smul_apply,smul_eq_mul,
      Int.natAbs_mul]
    unfold orientation
    split <;> simpa using bound i j
  have divs : (∑ i : Fin p, ∑ j : Fin p, ((residues Z d.value.natAbs)[i][j]).work) ≤
      p*p*(14+6*k) := by
    calc
      _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, (14+6*k) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa [residues] using signed_work_of_lt_pow (Z i j) d.value.natAbs k (size i j)
      _ = _ := by simp [mul_assoc]
  have det : d.ops ≤ 3*p^3 := MinorDet.integer_ops A
  have adj : a.ops ≤ p*p*(3*p^3) := MinorDet.adjugate_ops _
  change d.ops + a.ops + p*p + 3 +
    (∑ i : Fin p, ∑ j : Fin p, ((residues Z d.value.natAbs)[i][j]).work) ≤ _
  rw [Nat.add_mul,one_mul]
  omega


/-- Bits sufficient for every cofactor of a rank-p frame whose input entries
have absolute value at most H. -/
def frameCofactorBits (p H : Nat) := (Nat.clog 2 (p-1) + Nat.clog 2 H) * (p-1) + 1

private theorem cofactor_bits (p H : Nat) : (p-1).factorial * H^(p-1) < 2^frameCofactorBits p H := by
  let r := p-1
  have f : r.factorial ≤ (2^(Nat.clog 2 r))^r :=
    r.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) r) r)
  have h : H^r ≤ (2^(Nat.clog 2 H))^r := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) H) r
  have both := Nat.mul_le_mul f h
  rw [← Nat.mul_pow,← pow_add,← pow_mul] at both
  change r.factorial * H^r < 2^((Nat.clog 2 r + Nat.clog 2 H)*r+1)
  rw [pow_succ]
  have pos : 0 < 2^((Nat.clog 2 r + Nat.clog 2 H)*r) := Nat.two_pow_pos _
  omega

theorem Frame.ofMatrixWork_entry_ops (A : Mat p) (nz : A.det ≠ 0) (H : Nat)
    (height : ∀ i j, |A i j| ≤ (H : ℤ)) :
    (Frame.ofMatrixWork A nz).ops ≤ (p*p+1)*(3*p^3) + p*p + 3 + p*p*(14+6*frameCofactorBits p H) := by
  apply Frame.ofMatrixWork_ops
  intro i j
  have small : (A.adjugate i j).natAbs ≤ (p-1).factorial * H^(p-1) := by
    cases p with
    | zero => exact i.elim0
    | succ p =>
      have d := AlgorithmArithmeticCG.det_height (A.submatrix j.succAbove i.succAbove) (H : ℤ)
        (fun r c => height _ _)
      have q : |A.adjugate i j| ≤ ((p.factorial : ℤ) * (H : ℤ)^p) := by
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
        simpa using d
      rw [← Int.natCast_natAbs] at q
      exact_mod_cast q
  exact small.trans_lt (cofactor_bits p H)

end Multiflow.Algorithm.ArithmeticCone
