import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialAnswer

/-! Build the certificate for a selected physical row/column minor directly
from its entries. A singular selection is rejected before any cofactors
are computed. Feasible answers still pass the original graph checks. -/
namespace Multiflow.AlgorithmArithmetic.MinorDet
open Matrix
open AlgorithmArithmeticCG (Work)

private def cells {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :=
  Vector.ofFn fun i : Fin n => Vector.ofFn fun j : Fin n =>
    integer (A.updateRow j (Pi.single i 1))

def adjugate {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    Work (Matrix (Fin n) (Fin n) ℤ) :=
  let table := cells A
  ⟨fun i j => table[i][j].value, ∑ i : Fin n, ∑ j : Fin n, table[i][j].ops⟩

theorem adjugate_value {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    (adjugate A).value = A.adjugate := by
  ext i j
  simp [adjugate,cells,Matrix.adjugate_apply]

theorem adjugate_ops {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    (adjugate A).ops ≤ n*n*(3*n^3) := by
  let cost (i j : Fin n) := ((cells A)[i][j]).ops
  have each (i j : Fin n) : cost i j ≤ 3*n^3 := by
    simpa [cost,cells] using integer_ops (A.updateRow j (Pi.single i 1))
  have row (i : Fin n) : (∑ j, cost i j) ≤ ∑ _j : Fin n, 3*n^3 :=
    Finset.sum_le_sum (fun j _ => each i j)
  have total : (∑ i, ∑ j, cost i j) ≤ ∑ _i : Fin n, ∑ _j : Fin n, 3*n^3 :=
    Finset.sum_le_sum (fun i _ => row i)
  change (∑ i, ∑ j, cost i j) ≤ _
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    using total

end Multiflow.AlgorithmArithmetic.MinorDet

namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmArithmeticCG (Work)
open AlgorithmArithmetic.ModelI (BasicAnswer)
variable {G : Instance}

/-- Materialize the integer entries before any of the cofactor determinants
are evaluated. The caller accounts for forming a physical entry. -/
private def Minor.storedRows (b : Minor G) : Vector (Vector ℤ b.rank) b.rank :=
  Vector.ofFn fun i : Fin b.rank => Vector.ofFn (b.matrix i)

private def matrixOfRows {k : Nat} (rows : Vector (Vector ℤ k) k) :
    Matrix (Fin k) (Fin k) ℤ := fun i j => rows[i.val][j.val]

private theorem Minor.storedRows_eq (b : Minor G) : matrixOfRows b.storedRows = b.matrix := by
  ext i j
  simp [storedRows,matrixOfRows]

/-- Construct the determinant, its absolute value, and the signed adjugate.
The extra scalar charges allow for the determinant test, sign handling and
negation of all cofactor entries. -/
def Minor.certify (b : Minor G) : Work (Option (CertifiedMinor G)) :=
  let rows := b.storedRows
  let A := matrixOfRows rows
  let d := MinorDet.integer A
  if nz : d.value.natAbs = 0 then ⟨none, d.ops+2⟩ else
    let a := MinorDet.adjugate A
    let signed : Matrix (Fin b.rank) (Fin b.rank) ℤ := if d.value < 0 then
      let table := Vector.ofFn fun i : Fin b.rank => Vector.ofFn fun j : Fin b.rank => -a.value i j
      fun i j => table[i][j]
    else a.value
    ⟨some ⟨b, d.value.natAbs, Nat.pos_of_ne_zero nz,
      congrArg Int.natAbs ((MinorDet.integer_value A).trans (congrArg Matrix.det b.storedRows_eq)), signed, by
        dsimp only [signed, d, a]
        rw [MinorDet.integer_value, MinorDet.adjugate_value, show A = b.matrix from b.storedRows_eq]
        split
        · ext i j
          simp
        · rfl⟩,
      d.ops + a.ops + b.rank*b.rank + 3⟩

theorem Minor.certify_isSome (b : Minor G) :
    b.certify.value.isSome = true ↔ b.matrix.det ≠ 0 := by
  have det := (MinorDet.integer_value (matrixOfRows b.storedRows)).trans (congrArg Matrix.det b.storedRows_eq)
  unfold Minor.certify
  dsimp only
  split
  · rename_i h
    have z : b.matrix.det = 0 := Int.natAbs_eq_zero.mp ((congrArg Int.natAbs det).symm.trans h)
    simp [z]
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro z
    exact h ((congrArg Int.natAbs det).trans (by simp [z]))

theorem Minor.certify_ops (b : Minor G) :
    b.certify.ops ≤ (b.rank*b.rank+1)*(3*b.rank^3) + b.rank*b.rank + 3 := by
  have d := MinorDet.integer_ops (matrixOfRows b.storedRows)
  have a := MinorDet.adjugate_ops (matrixOfRows b.storedRows)
  unfold Minor.certify
  dsimp only
  split <;> simp only [Nat.add_mul,one_mul] <;> omega

def Minor.decode? (b : Minor G) : Option (BasicAnswer G) :=
  b.certify.value.bind fun c => (Candidate.minor c).decode

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
