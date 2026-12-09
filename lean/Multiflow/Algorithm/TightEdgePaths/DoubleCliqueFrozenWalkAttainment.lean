import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkDual
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkValue
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkBalance
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPhysicalRoles
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkCompare

/-! Match the reward of the physical rows emitted by the frozen reader
with the certified parent dual cost. The equality is independent of the
numbering of the local unit records. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly
open private cost_div from Multiflow.Model.Duality.DoubleCliqueOptimalPrice

variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
    (dual : PinnedDuality B.G) (atom : D.Atomic)
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
    (classes : ∀ r : D.Record, SegmentClass B.c (D.islandSegment r))

include dual classes

/-- The weight of the parsed, cycle-erased routes equals the original
dual optimum for any genuinely submitted atomic saturated cut data. -/
theorem physical_counted_value (nd : NoSleeves.NoDirect B.c) :
    let A := physicalInput B D index
    let ok := physical_valid B D index atom sat
    value (interpret 2 (A.countedPaths ok)) =
      dualCost B.G B.c (fun e => (cutLength B.c e : ℝ) / cutScale B.G B.c) := by
  classical
  let A := physicalInput B D index
  let ok := physical_valid B D index atom sat
  let P := physicalRoles B D index dual atom sat classes
  have labels (i : Fin a) (side : Bool) :
      P.blue (i,side) = ((D.islandSegment (index i)).arm side).blue :=
    (D.port_map (recordEnds B D index (i,side)) (fun _ u => u.blue)).symm
  have reward := A.counted_reward_by_records ok P (fun p free =>
    physical_chain_proper B D index ok (A.journey ok p free).path)
  simp only [labels,Segment.arm,Bool.false_eq_true,if_false,if_true] at reward
  have fees := (physical_fee_dual B D index atom sat nd).symm.trans
    (record_price_sum B D index dual classes atom sat)
  change value (interpret 2 (A.countedPaths ok)) = _
  rw [← reward] at fees
  rw [RawPaths.value_interpret,cost_div]
  have positive : (0 : ℝ) < cutScale B.G B.c := by exact_mod_cast (all_minimizers_price B.c dual).1
  apply (div_eq_div_iff (by norm_num) positive.ne').2
  push_cast
  linarith only [fees, mul_comm (cutScale B.G B.c : ℝ) (RawPaths.rewardUnits (A.countedPaths ok) : ℝ)]

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
