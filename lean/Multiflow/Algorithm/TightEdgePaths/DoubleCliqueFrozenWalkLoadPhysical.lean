import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkCompareBill
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoadRows

/-! Every physical edge passes the executable capacity test on the whole
frozen table, in the same original edge IDs used by the cut. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly
variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))

theorem physical_countedCapacity (nd : NoSleeves.NoDirect B.c) :
    RawPaths.checkCapacity B.c 2 ((physicalInput B D index).countedPaths (physical_valid B D index atom sat)) = true := by
  apply decide_eq_true
  refine ⟨by decide,fun e => ?_⟩
  let A := physicalInput B D index
  have valid := physical_valid B D index atom sat
  have paid := A.countedPaths_load valid e
  have budget := physical_charge_le B D index valid atom sat nd e
  have twice : 2 * RawPaths.loadUnits (A.countedPaths valid) e ≤ 4 * B.c e := paid.trans budget
  change RawPaths.loadUnits (A.countedPaths valid) e ≤ 2 * B.c e
  omega

include atom sat in
/-- The records actually returned by the whole-family reader always parse
to feasible half-grid paths under the original physical capacities. -/
theorem physical_runAll_feasible (nd : NoSleeves.NoDirect B.c) :
    ∃ rows ps, (physicalInput B D index).runAll = some rows ∧ RawPaths.parse B.G rows = some ps ∧
      RawPaths.checkCapacity B.c 2 ps = true ∧
      Feasible B.G B.c (interpret 2 ps) ∧ OnGrid 2 (interpret 2 ps) := by
  let A := physicalInput B D index
  have valid := physical_valid B D index atom sat
  let ps := A.countedPaths valid
  have emitted := A.runAll_render valid
  have parsed := A.runAll_parse valid
  rw [emitted] at parsed
  have cap := physical_countedCapacity B D index atom sat nd
  exact ⟨_,ps,emitted,parsed,cap,RawPaths.checkCapacity_sound B.c 2 ps cap⟩

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
