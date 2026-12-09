import Multiflow.Results.Unweighted.DoubleCliqueHiraiParallel
import Multiflow.Results.Unweighted.DoubleCliqueHiraiPriceParity
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedValueGrid
import Lean

/-! Audit the graph reductions and the dual constructions independently of
the literature implication for the full unweighted spectrum. -/
open Lean Elab Command Multiflow.DoubleClique in
run_cmd do
  let roots := [``HiraiSplit.reduce_parallel, ``HiraiExtended.critical_short_link,
    ``HiraiStar.first_complex_duality, ``SameColourPacking.euler_value_halfIntegral,
    ``SameColourPacking.general_value_quarterIntegral]
  let env ← getEnv
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := state.axioms.filter fun ax => !(allowed.contains ax)
  unless unexpected.isEmpty do throwError "Unexpected unweighted transfer axioms: {unexpected}"
  logInfo m!"Audited unweighted reductions and dual constructions: {state.axioms.qsort Name.lt}"
