import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgePaths
import Multiflow.Existence.InternalEdges.DoubleCliqueCutComponents
import Multiflow.Existence.Splitting.MetricThreeSplitMonotone
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryRateReal
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverSize
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverSolver
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverWork
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTightReply
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeEndpointLabels
import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmCount
import Lean

/-! Kernel audit for the compact manuscript, Lemmas 6.1, 6.2, 6.4,
7.3, B.1, B.5 and C.5. -/
open Lean Elab Command Multiflow Multiflow.DoubleClique in
run_cmd do
  let roots := [
    ``Island.MixedTagLift.exists_cutting_unit_edge, ``Island.MixedTagLift.cutting_unit_edge, ``Island.MixedTagLift.corner_smaller, ``Island.MixedTagLift.lift_simple_paths,
    ``Island.RedShareInterval.simple_paths_half_of_no_pure_cut, ``Island.RedShareInterval.simple_path_range, ``Island.RedShareInterval.original_range, ``Island.RedShareInterval.half_of_no_pure_cut,
    ``Island.Frozen.component_cut_criterion, ``Island.Frozen.cut_shares_and_grid,
    ``MetricThreeSplit.three_split_loss, ``MetricThreeSplit.split_loss_nonnegative,
    ``OptimizedPricing.SparseNewton.ValueQuery.sparse_value_queries,
    ``ConstantCover.solveCover_correct, ``ConstantCover.sweepOps_le_cubic,
    ``ConstantCover.runMatrix_correct, ``ConstantCover.matrix_answer_exists,
    ``ConstantCover.matrix_size, ``ConstantCover.matrix_width, ``ConstantCover.matrix_linear_size,
    ``Island.BridgeTightAugmentation.run_spec, ``Island.BridgeTightAugmentation.heavy_of_near, ``Island.BridgeTightLabels.classify_spec,
    ``Island.BridgeTightLabels.runEndpoint_spec,
    ``naturalArm_normal_form_count]
  let env ← getEnv
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := state.axioms.filter fun ax => !(allowed.contains ax)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in the compact manuscript proofs: {unexpected}"
  logInfo m!"Audited {roots.length} compact manuscript declarations: {state.axioms.qsort Name.lt}"

namespace Multiflow.DoubleClique.CompactLemmaChecks
open ConstantCover Island.EdgePriceQuery

private def unitEdge : Network 1 1 where
  nV := 2
  nE := 1
  edge := fun _ => (0,1)
  terminal := finSumFinEquiv
  terminal_injective := finSumFinEquiv.injective

-- Exercise the numerical solver and the sweep, including back-substitution.
#guard (solveCover (G := unitEdge) (by decide) (by decide) (fun _ => 1) Finset.univ).any
  (fun f => decide (0 < edgeLength f ⟨0,by decide⟩))

end Multiflow.DoubleClique.CompactLemmaChecks
