import Multiflow.Complexity.Registers.DoubleCliqueEliminationExecution
import Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters

/-! The two matrices are taken from the selected compact columns and the
fallback frame built from this certificate. Bound actual pivot scans and
all rational row operations on either physical input path. -/
namespace Multiflow.DoubleClique.EliminationExecution

open Matrix CompactTightSystem GramInputRegisters InputPolynomial
open private selected compactCost frameCost from Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
open private store from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private table from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open Multiflow.AlgorithmArithmetic Multiflow.AlgorithmArithmeticCG
open private eliminateRows from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet

variable {n m : ℕ} {G : Network n m}

/-- The same integer input passed to the cofactor determinant in the
compact encoder, after selecting the support on the repaired point. -/
def certificateMatrix (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  let b := selected hn hm c
  let A : Matrix (Fin (rowCount G)) (Fin b.rank) ℤ :=
    fun i j => (table hn hm c).coeff i (b.col j)
  store (A.transpose*A)

/-- The matrix passed to the determinant in the Euler fallback, also used
for doubled capacities by the general solver. -/
def frameMatrix (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :=
  let cert := RoundedOriginalSolver.certificate hn hm c
  let a := initial G cert.val
  (SparseCapacityReduction.prepareCone c even a (check_initial G c cert.val cert.property)).setup.value.f.A

def Checked {p : ℕ} (A : Matrix (Fin p) (Fin p) ℤ) (W : ℕ) : Prop :=
  let tape := run p (Vector.ofFn fun i => Vector.ofFn fun j => (A i j:ℚ))
  tape.1.num = (MinorDet.integer A).value ∧ tape.2.length ≤ (MinorDet.integer A).ops ∧
    ∀ op∈tape.2, ∀ z∈op.registers, numdenWidth z ≤ W

private theorem checked {p B W : ℕ} (A : Matrix (Fin p) (Fin p) ℤ)
    (eliminated : CompactRecoveryBits.EliminationFits B p
      (Vector.ofFn fun i => Vector.ofFn fun j => (A i j:ℚ))) (room : 3*B+1≤W) :
    Checked A W := by
  refine ⟨congrArg Rat.num (value ..),charge ..,?_⟩
  intro op mem z hz
  exact (fits_length (registers _ eliminated op mem z hz)).trans room

private theorem fromCertificate {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (h : Certificate hn hm c W) : Checked (certificateMatrix hn hm c) W := by
  apply checked _ h.2.1.elimination
  exact (budget_covers ..).1.trans h.1

private theorem fromFrame {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    {even : InnerEuler G c} (h : Frame hn hm c even W) : Checked (frameMatrix hn hm c even) W := by
  apply checked _ h.2.1.elimination
  let L := FastFrameBits.basisBits G
  have room : budget G.nE (FastFrameBits.gramBits G.nE L) (CompactRecoveryBits.determinantBits G.nE L) 0 ≤ W := h.1
  exact (budget_covers G.nE (FastFrameBits.gramBits G.nE L) (CompactRecoveryBits.determinantBits G.nE L) 0).1.trans room

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let W := C*(input G c)^k
      Checked (certificateMatrix hn hm t) W ∧
        ∀ even : InnerEuler G t, Checked (frameMatrix hn hm t even) W := by
  obtain ⟨C,k,bound⟩ := GramInputRegisters.both
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t mode
  obtain ⟨hc,hd,fc,fd⟩ := bound hn hm G c
  rcases mode with eq | eq <;> subst t
  · exact ⟨fromCertificate hc,fun even => fromFrame (fc even)⟩
  · exact ⟨fromCertificate hd,fun even => fromFrame (fd even)⟩

end Multiflow.DoubleClique.EliminationExecution
