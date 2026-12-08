import Multiflow.Optimization.Pricing.AlgorithmArithmeticModelIIMatrixFrame
import Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer

/-! Construct the lattice frame with one determinant and one exact rational
Gram solve per column. The signed division used to initialize its residue
table is the same counted binary routine as in the original frame. -/
namespace Multiflow.Algorithm.ArithmeticCone

open Matrix ArithmeticDivision AlgorithmArithmetic
open AlgorithmArithmeticCG (Work)
open private multiply gram_spd from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private orientation orientation_unit orientation_det residues cofactor_bits
  from Multiflow.Optimization.Pricing.AlgorithmArithmeticModelIIMatrixFrame
variable {p : ℕ}

private abbrev f := Int.castRingHom ℚ
private def solveColumn (H A : Mat p) (j : Fin p) :=
  AlgorithmArithmeticCG.solve (multiply H) (Vector.ofFn fun k => (A j k:ℚ))

private theorem cast_columns (A : Mat p) (nz : A.det≠0) :
    LinearIndependent ℚ (A.map f).col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [show (A.map f).det = (A.det:ℚ) from (f.map_det A).symm]
  exact_mod_cast nz

private theorem column_spec (A : Mat p) (nz : A.det≠0) (j i : Fin p) :
    let H := A.transpose*A
    (A.det:ℚ) * (solveColumn H A j).value[i] = (A.adjugate i j:ℚ) := by
  let H := A.transpose*A
  let B := A.map f
  let u := AlgorithmArithmeticCG.coordinates (solveColumn H A j).value
  have gram : (H.map f) = B.transpose*B := Matrix.ext (fun i k => f.map_matrix_mul A.transpose A i k)
  have pd := gram_spd A (cast_columns A nz)
  have solved := AlgorithmArithmeticCG.solve_exact (multiply H) ((H.map f).mulVecLin)
    (fun v => by funext i; simp [multiply,AlgorithmArithmeticCG.coordinates]) pd
    (Vector.ofFn fun k => (A j k:ℚ))
  have sys : (H.map f).mulVec u = B.transpose.mulVec (Pi.single j 1) := by
    rw [mulVec_single_one]
    apply solved.trans
    funext k
    simp [AlgorithmArithmeticCG.coordinates,B]
  rw [gram,←mulVec_mulVec] at sys
  have lin := cast_columns A.transpose (by simpa using nz)
  have inj : Function.Injective (B.transpose.mulVec) := Matrix.mulVec_injective_iff.mpr lin
  have one := inj sys
  have det : (A.det:ℚ) = B.det := f.map_det A
  have adj : A.adjugate.map f = B.adjugate := f.map_adjugate A
  have eq := congrArg (A.adjugate.map f).mulVec one
  rw [mulVec_mulVec,adj,adjugate_mul,smul_mulVec_assoc,one_mulVec,mulVec_single_one,←adj,←det] at eq
  exact congrFun eq i

private def fastAdj (A : Mat p) (d : ℤ) : Work (Mat p) :=
  let H := storeMatrix (A.transpose*A)
  let solves := Vector.ofFn (solveColumn H A)
  let values := squareValues (fun i j => ((d:ℚ)*(solves[j].value)[i]).num)
  ⟨squareRead values,2*p^3+(∑ j : Fin p,solves[j].ops)+2*p^2⟩

private theorem fastAdj_eq (A : Mat p) (nz : A.det≠0) :
    (fastAdj A A.det).value=A.adjugate := by
  ext i j
  simp only [fastAdj,storeMatrix_eq,squareRead_values,Fin.getElem_fin,Vector.getElem_ofFn]
  exact (congrArg Rat.num (column_spec A nz j i)).trans (Rat.num_intCast _)

private theorem fastAdj_work (A : Mat p) (d : ℤ) : (fastAdj A d).ops ≤ 24*(p+1)^4 := by
  let H := storeMatrix (A.transpose*A)
  let U := 2*p+p*(2*p*p+10*p+3)
  have each (j : Fin p) : (solveColumn H A j).ops ≤ U :=
    AlgorithmArithmeticCG.solve_within (multiply H) (fun _ => le_rfl) _
  have cols : (∑ j, (solveColumn H A j).ops) ≤ p*U := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [fastAdj,Fin.getElem_fin,Vector.getElem_ofFn]
  change 2*p^3+(∑ j,(solveColumn H A j).ops)+2*p^2 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add_left cols _) _).trans
  dsimp only [U]
  nlinarith only [Nat.zero_le p,Nat.zero_le (p^2),Nat.zero_le (p^3),Nat.zero_le (p^4)]

/-- Initialize a frame using the stored Gram product of the input basis. -/
def Frame.fastWork (A : Mat p) (nz : A.det≠0) : Work (Frame p) := by
  let d := MinorDet.integer A
  let a := fastAdj A d.value
  let s := orientation d.value
  let Z : Mat p := squareRead (squareValues (s • a.value))
  let T := residues Z d.value.natAbs
  have eqd : d.value=A.det := MinorDet.integer_value _
  have adj : a.value=A.adjugate := by dsimp only [a];rw [eqd,fastAdj_eq A nz]
  have det : s*A.det=(d.value.natAbs:ℤ) := by rw [←eqd];exact orientation_det _
  let frame : Frame p := ⟨A,Z,(fun i j => T[i][j].rem),d.value.natAbs,by
    rw [eqd]; exact Int.natAbs_pos.mpr nz,s,orientation_unit _,det,by
    simp only [Z,squareRead_values,adj,Algebra.smul_mul_assoc,adjugate_mul,smul_smul,det],by
    simp only [Z,squareRead_values,adj,Algebra.mul_smul_comm,mul_adjugate,smul_smul,det],by
    intro i j; simp [T,residues,signed_spec]⟩
  exact ⟨frame,d.ops+a.ops+p*p+3+∑ i : Fin p, ∑ j : Fin p,T[i][j].work⟩

@[simp] theorem Frame.fastWork_A (A : Mat p) (nz : A.det≠0) : (Frame.fastWork A nz).value.A=A := rfl

@[simp] theorem Frame.fastWork_d (A : Mat p) (nz : A.det≠0) :
    (Frame.fastWork A nz).value.d=A.det.natAbs := congrArg Int.natAbs (MinorDet.integer_value A)

theorem Frame.fastWork_ops (A : Mat p) (nz : A.det≠0) (k : ℕ)
    (bound : ∀ i j, (A.adjugate i j).natAbs < 2^k) :
    (Frame.fastWork A nz).ops ≤ 32*(p+1)^4 + p*p*(14+6*k) := by
  let d := MinorDet.integer A
  let a := fastAdj A d.value
  let Z : Mat p := squareRead (squareValues (orientation d.value • a.value))
  have eq : a.value=A.adjugate := by simp [a,d,MinorDet.integer_value,fastAdj_eq A nz]
  have small (i j : Fin p) : (Z i j).natAbs < 2^k := by
    simp only [Z,squareRead_values,eq,Matrix.smul_apply,smul_eq_mul,Int.natAbs_mul]
    unfold orientation
    split <;> simpa using bound i j
  have divs : (∑ i : Fin p, ∑ j : Fin p, ((residues Z d.value.natAbs)[i][j]).work) ≤ p*p*(14+6*k) := by
    calc
      _ ≤ ∑ _i : Fin p, ∑ _j : Fin p,(14+6*k) := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
          simpa [residues] using signed_work_of_lt_pow (Z i j) d.value.natAbs k (small i j)))
      _ = _ := by simp [mul_assoc]
  have dt := MinorDet.integer_ops A
  have ad := fastAdj_work A d.value
  change d.ops+a.ops+p*p+3+(∑ i : Fin p, ∑ j : Fin p, ((residues Z d.value.natAbs)[i][j]).work) ≤ _
  refine Nat.add_le_add ?_ divs
  change d.ops ≤ 3*p^3 at dt
  change a.ops ≤ 24*(p+1)^4 at ad
  nlinarith only [dt,ad,Nat.zero_le p,Nat.zero_le (p^2),Nat.zero_le (p^3),Nat.zero_le (p^4)]

theorem Frame.fastWork_height (A : Mat p) (nz : A.det≠0) (H : ℕ) (height : ∀ i j, |A i j| ≤ (H:ℤ)) :
    (Frame.fastWork A nz).ops ≤ 32*(p+1)^4 + p*p*(14+6*frameCofactorBits p H) := by
  apply Frame.fastWork_ops
  intro i j
  apply LT.lt.trans_le' (cofactor_bits p H)
  cases p with
  | zero => exact i.elim0
  | succ p =>
    have d := AlgorithmArithmeticCG.det_height (A.submatrix j.succAbove i.succAbove) (H:ℤ)
      (fun r c => height _ _)
    have q : |A.adjugate i j| ≤ ((p.factorial:ℤ)*(H:ℤ)^p) := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
      simpa using d
    rw [←Int.natCast_natAbs] at q
    exact_mod_cast q

end Multiflow.Algorithm.ArithmeticCone
