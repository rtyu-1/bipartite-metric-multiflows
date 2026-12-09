import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticBasis
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The signed adjugate satisfies the integer certificate checked by the
residue pass. The determinant sign occurs only in the proof of existence. -/
namespace Multiflow.AlgorithmArithmetic.Residue
open AlgorithmFlow Matrix
variable {G : Instance} {P : ArcPoint G}

structure StoredAdjugate (b : Basis P) where
  entries : Matrix (Fin b.rank) (Fin b.rank) ℤ
  correct : entries*b.matrix = (P.denominator:ℤ) • 1

theorem Basis.hasStoredAdjugate (b : Basis P) (h : P.denominator=b.matrix.det.natAbs) :
    Nonempty (StoredAdjugate b) := by
  by_cases sign : 0 ≤ b.matrix.det
  · exact ⟨⟨b.matrix.adjugate,by rw [h,Int.natCast_natAbs,abs_of_nonneg sign,b.matrix.adjugate_mul]⟩⟩
  · exact ⟨⟨-b.matrix.adjugate,by
      rw [h,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge sign),neg_mul,b.matrix.adjugate_mul,neg_smul]⟩⟩

def StoredAdjugate.numerators {b : Basis P} (a : StoredAdjugate b) : NumeratorMap P :=
  b.numeratorMap a.entries a.correct

end Multiflow.AlgorithmArithmetic.Residue
