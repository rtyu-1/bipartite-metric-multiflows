import Multiflow.Complexity.Rounding.DoubleCliqueProtectedReaderBits
import Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid

/-! The exact last correction of the rounded sign trial first forms C v
and reads an independent-column solution. It then subtracts the expanded
solution from the original trial. All of these use the same stored trial. -/
namespace Multiflow.DoubleClique.KernelCorrectionBits

open Matrix KernelSnap
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private applyReader from Multiflow.Complexity.Rounding.DoubleCliqueProtectedReaderBits
open private extract from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary

variable {E d : ℕ}

private theorem cs {k : ℕ} (f : Fin k → ℚ) : coordinates (Vector.ofFn f)=f :=
  funext fun i => Vector.getElem_ofFn i.isLt

structure Trace (C : ZMatrix E d) (v : Fin d → ℚ) (L : ℕ) : Prop where
  products : ∀ i j,Fits L ((rational C) i j*v j)
  partialSums : ∀ i (l : List (Fin d)),l.length≤d →
    Fits ((L+1)*d) ((l.map fun j => (rational C) i j*v j).sum)
  gram : ProtectedReaderBits.ExtractTrace C ((rational C).mulVec v) ((L+1)*d)
  output : ∀ j, (solve C v).point[j] = v j-applyReader C ((rational C).mulVec v) j ∧
    Fits (RepairStateBits.snapBits E d 0 L) ((solve C v).point[j])

theorem trace (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (v : Fin d → ℚ)
    (L : ℕ) (hv : ∀ i,Fits L (v i)) : Trace C v L := by
  have cell i j : Fits 0 ((rational C) i j) := int_fits _ 0 (by simpa using unit i j)
  have term i j : Fits L ((rational C) i j*v j) := by
    simpa only [Nat.zero_add] using Fits.product (cell i j) (hv j)
  refine ⟨term,?_,ProtectedReaderBits.extract_trace C unit _ _ (fun i => sumFits _ _ (term i)),?_⟩
  · intro i l le
    exact (Fits.listSum l _ _ (fun j _ => term i j)).widen (Nat.mul_le_mul_left _ le)
  · intro j
    constructor
    · simp only [solve,SignReader.signedAnchor,extract,applyReader,Fin.getElem_fin,Vector.getElem_ofFn,cs]
    · exact RepairStateBits.snap_fits C 0 (fun e j => by simpa using unit e j) v L hv j

/-- The trial computed from the compact graph, at the precision chosen by
the physical sign reader. Both early acceptance and Newton recovery use
this same exact correction upon return. -/
theorem physical {n m : ℕ} {G : Network n m} (hn : 0<n) (f : Island.Pinned G)
    (q : Fin (CompactTightSystem.colCount G) → ℚ)
    (pos : 0 < RepairSchedule.precision (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G) 2)
    (hr : ∀ i, |q i|≤1) (feasible)
    (qden : ∀ i,(q i).den ∣ RepairSchedule.precision (CompactTightSystem.rowCount G)
      (CompactTightSystem.colCount G) 2) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let C := CompactTightSystem.matrix hn f
    let tab := SparseCoefficients.compact hn f
    let t := sparseTrial C tab.cells (SparseCoefficients.compact_matrix hn f).symm
      (RepairComparisonGrid.repairAuxiliary tab.cells) q (RepairSchedule.precision E d 2) pos hr feasible
    Trace C (coordinates t.point) (RepairNewtonBits.graphTrialBits E d tab.cells.length 0 2) := by
  dsimp only
  rw [RepairComparisonGrid.repairAuxiliary_eq]
  exact trace _ (fun i j => CompactTightSystem.entry_bound hn f _ _) _ _
    (fun j => RepairNewtonBits.physical_trial_fits hn f q pos hr feasible qden j)

end Multiflow.DoubleClique.KernelCorrectionBits
