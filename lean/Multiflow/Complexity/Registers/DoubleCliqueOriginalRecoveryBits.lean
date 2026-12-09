import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
import Multiflow.Complexity.Rounding.DoubleCliqueProtectedReaderBits
import Multiflow.Complexity.Rounding.DoubleCliqueSupportPivotBits

/-! Relate the bounded nonnegative solution and support pivots to the
actual certificate on the physical graph. The only inputs to the public
statement are the network, its capacities, and positive terminal arities. -/
namespace Multiflow.DoubleClique.OriginalRecoveryBits

open CompactTightSystem Island Island.EdgePriceQuery
open AlgorithmArithmetic.InitialBox.Physical (activeColumns)
open private sys from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend

variable {n m : ℕ} {G : Network n m}

abbrev rhsTable (G : Network n m) (c : Fin G.nE → ℕ) :=
  fun i : Fin (rowCount G) => (Vector.ofFn (CompactTightRead.rhs G c))[i]

def denominatorBits (E d nz : ℕ) := CompactRecoveryBits.weightBits E d 0 +
  d*ProtectedReaderBits.denIncrement E d 1 (RepairNewtonBits.graphTrialBits E d nz 0 2)
def magnitudeBits (E d nz A : ℕ) := CompactRecoveryBits.weightBits E d A +
  d*ProtectedReaderBits.magIncrement E d 1 (RepairNewtonBits.graphTrialBits E d nz 0 2)

/-- Uniform increment for one sign correction. The factorial in the
Hoffman scale enters through its binary logarithm only. -/
def maxTrial (E d : ℕ) := RepairNewtonBits.graphTrialBits E d (3*d) 0 2

private theorem scale_size (E d : ℕ) :
    let R := 60*RepairSchedule.size E d*RepairSchedule.logarithm E d 2 + 2
    ProtectedReaderBits.amplitudeBits E d 2 ≤ R ∧ (StrongFeasibility.scale E d 1).size ≤ R := by
  let K := RepairSchedule.scale E d 2
  let u := Nat.clog 2 K
  have lg : u ≤ 60*RepairSchedule.size E d*RepairSchedule.logarithm E d 2 := RepairSchedule.scale_log E d 2
  have le : K ≤ 2^u := Nat.le_pow_clog (by decide) K
  have kp : 1 ≤ 2^u := Nat.one_le_two_pow
  have amp : 2+d*SignReader.height E d 2 ≤ K+1 := by dsimp only [K,RepairSchedule.scale]; omega
  have upper : K+1 ≤ 2^(u+1) := by rw [pow_succ]; omega
  have hs := Nat.size_le_size (amp.trans upper)
  have hk := Nat.size_le_size le
  rw [Nat.size_pow] at hs hk
  change (2+d*SignReader.height E d 2).size ≤ _ ∧ K.size ≤ _
  exact ⟨by omega,by omega⟩

private theorem trial_length_mono (E d a b : ℕ) (hle : a≤b) :
    RepairNewtonBits.graphTrialBits E d a 0 2 ≤ RepairNewtonBits.graphTrialBits E d b 0 2 := by
  dsimp only [RepairNewtonBits.graphTrialBits,RepairNewtonBits.answerBits,RepairNewtonBits.phaseInputBits,
    RepairAffineRounding.resetBits,RepairAffineRounding.coefficientBits,RepairAffineRounding.gramBits,
    AlgorithmArithmeticCG.TraceBits.solutionBits]
  gcongr

private theorem direction_length_mono (E d a b : ℕ) (hle : a≤b) :
    RepairStateBits.snapBits E d 2 a ≤ RepairStateBits.snapBits E d 2 b := by
  dsimp only [RepairStateBits.snapBits,RepairAffineRounding.coefficientBits,RepairAffineRounding.gramBits,
    AlgorithmArithmeticCG.TraceBits.solutionBits]
  gcongr

/-- Eliminate the label-dependent sparsity and the factorial in the
Hoffman scale from the terms in the encoding bound. -/
theorem input_envelope (hn : 0<n) (f : Island.Pinned G) :
    let E := rowCount G
    let d := colCount G
    let nz := (SparseCoefficients.compact hn f).cells.length
    let R := 60*RepairSchedule.size E d*RepairSchedule.logarithm E d 2 + 2
    nz≤3*d ∧ ProtectedReaderBits.amplitudeBits E d 2 ≤ R ∧
      (StrongFeasibility.scale E d 1).size ≤ R ∧
      RepairStateBits.snapBits E d 2 (RepairNewtonBits.graphTrialBits E d nz 0 2) ≤
        RepairStateBits.snapBits E d 2 (maxTrial E d) := by
  let E := rowCount G
  let d := colCount G
  have h := SparseCoefficients.compact_length hn f
  exact ⟨h,(scale_size E d).1,(scale_size E d).2,direction_length_mono E d _ _ (trial_length_mono E d _ _ h)⟩

/-- The actually returned certificate is decoded from this repaired point.
All support pivots after it, and the final integer basis fields, are bounded
in terms of the original graph and the bits of its largest capacity. -/
theorem actual_recovery (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
    let t := (SparseCoefficients.compactMeasured hn f.val).value
    let C := t.coeff
    let b := rhsTable G c
    let E := rowCount G
    let d := colCount G
    let L := (Finset.univ.sup c).size
    let B := denominatorBits E d t.cells.length
    let A := magnitudeBits E d t.cells.length L
    let z := RoundedOriginalSolver.repairedPoint hn hm c
    ∃ (feas : (KernelSnap.rational C).mulVec z = fun i => (b i:ℚ))
      (nn : ∀ i,0≤z i) (eqC : C=matrix hn f.val) (eqB : b=CompactTightRead.rhs G c),
      let basis := (CompactBasisWeights.encode C b z feas nn).val.value
      RoundedOriginalSolver.certificate hn hm c = (CompactBasisRead.certified C eqC (eqB ▸ basis)).value ∧
      ProtectedReaderBits.Stored B A z ∧
      (∀ {j y}, SupportPivotBits.Visits C b z j y → j≤d ∧
        ProtectedReaderBits.Stored (B+j*SupportPivotBits.denStep E d) (A+j*SupportPivotBits.magStep E d) y) ∧
      (basis.den:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d L ∧
      ∀ i : Fin basis.rank,(basis.units[i]:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d L := by
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  let t := (SparseCoefficients.compactMeasured hn f.val).value
  let C := t.coeff
  let b := rhsTable G c
  let E := rowCount G
  let d := colCount G
  let L := (Finset.univ.sup c).size
  have eqC : C=matrix hn f.val := SparseCoefficients.compact_coeff hn f.val
  have sparse : KernelSnap.rational C = AlgorithmArithmetic.InitialCentral.SparseNewton.matrix t.cells := by
    rw [eqC]; exact (SparseCoefficients.compact_matrix hn f.val).symm
  have small (i j) : |C i j|≤1 := eqC ▸ entry_bound hn f.val _ _
  have eqB : b=CompactTightRead.rhs G c := funext fun i => Vector.getElem_ofFn i.isLt
  have can : ∃ z,(KernelSnap.rational C).mulVec z = (fun i => (b i:ℚ)) ∧ ∀ i,0≤z i := by
    obtain ⟨z,nn,ok⟩ := feasible hn hm c f.val f.property
    exact ⟨z, by rw [eqC,eqB]; simpa only [cast_rhs] using ok,nn⟩
  let repair := RepairWithAuxiliary.solveRhs C t.cells sparse 1 small (fun i => (b i:ℚ)) can
    (RepairComparisonGrid.repairAuxiliary t.cells)
  have stored : ProtectedReaderBits.Stored (denominatorBits E d t.cells.length)
      (magnitudeBits E d t.cells.length L) repair.point := by
    dsimp only [repair]
    rw [RepairComparisonGrid.repairAuxiliary_eq]
    exact ProtectedReaderBits.physical_repair_bits hn c f.val t rfl sparse small can
  refine ⟨repair.affine, repair.nonnegative,eqC,eqB,rfl,stored,?_,?_⟩
  · intro j y visit
    obtain ⟨drop,h⟩ := SupportPivotBits.visited_stored C small b repair.point _ _ stored visit
    have width : (activeColumns repair.point).card ≤ d := by simpa only [Finset.card_univ,Fintype.card_fin] using (activeColumns repair.point).card_le_univ
    exact ⟨by omega,h⟩
  · apply (CompactRecoveryBits.compact_encode_bits C small b L _ repair.point repair.affine repair.nonnegative).2
    intro i
    rw [show b i = _ from congrFun eqB i, CompactTightRead.rhs]
    cases (rowNumber G).symm i with
    | inl e => exact (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
    | inr j => exact Nat.zero_le _

/-- Every pivot out of the actual repaired point keeps the same bounds,
indexed by its distance from the start of support reduction. -/
theorem actual_support_visits (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
    let t := (SparseCoefficients.compactMeasured hn f.val).value
    let C := t.coeff
    let b := rhsTable G c
    let E := rowCount G
    let d := colCount G
    let L := (Finset.univ.sup c).size
    let B := denominatorBits E d t.cells.length
    let A := magnitudeBits E d t.cells.length L
    let z := RoundedOriginalSolver.repairedPoint hn hm c
    ∀ {j y}, SupportPivotBits.Visits C b z j y → j≤d ∧
      ProtectedReaderBits.Stored (B+j*SupportPivotBits.denStep E d) (A+j*SupportPivotBits.magStep E d) y := by
  obtain ⟨_,_,_,_,_,_,visits,_⟩ := actual_recovery hn hm c
  exact visits

/-- Existential form used when only the resulting certificate is needed. -/
theorem certificate_recovery (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
    let t := (SparseCoefficients.compactMeasured hn f.val).value
    let C := t.coeff
    let b := rhsTable G c
    let E := rowCount G
    let d := colCount G
    let L := (Finset.univ.sup c).size
    let B := denominatorBits E d t.cells.length
    let A := magnitudeBits E d t.cells.length L
    ∃ (z : Fin d → ℚ) (feas : (KernelSnap.rational C).mulVec z = fun i => (b i:ℚ))
      (nn : ∀ i,0≤z i) (eqC : C=matrix hn f.val) (eqB : b=CompactTightRead.rhs G c),
      let basis := (CompactBasisWeights.encode C b z feas nn).val.value
      RoundedOriginalSolver.certificate hn hm c = (CompactBasisRead.certified C eqC (eqB ▸ basis)).value ∧
      ProtectedReaderBits.Stored B A z ∧
      (∀ {j y}, SupportPivotBits.Visits C b z j y → j≤d ∧
        ProtectedReaderBits.Stored (B+j*SupportPivotBits.denStep E d) (A+j*SupportPivotBits.magStep E d) y) ∧
      (basis.den:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d L ∧
      ∀ i : Fin basis.rank,(basis.units[i]:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d L :=
  ⟨RoundedOriginalSolver.repairedPoint hn hm c, actual_recovery hn hm c⟩

end Multiflow.DoubleClique.OriginalRecoveryBits
