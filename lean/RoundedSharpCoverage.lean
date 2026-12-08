import RoundedLeafCoverage
import RoundedSharpWork
import Multiflow.Algorithm.LineMetrics.DoubleCliqueSharpLineWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPole

/-! Inspect the executable calls specific to the sharp small-arity solver.
Checking each higher-order callback from its own entry complements the
binder at its caller. Numeric endpoints are kernel-checked separately. -/
namespace Multiflow.DoubleClique.RoundedSharpCoverage
open Lean Elab Command OptimizedPricing Island
open private fields belongs from RoundedBitCoverage
open private checkPowers from RoundedLeafCoverage
open private RoundedSharpWork.broad RoundedSharpWork.narrow RoundedSharpWork.pairEuler RoundedSharpWork.pairGeneral RoundedSharpWork.finish from RoundedSharpWork
open private RoundedTwoPole.certificate from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPole
open private LineFlow.numeratorRead LineFlow.incidence LineFlow.measured from Multiflow.Algorithm.LineMetrics.DoubleCliqueSharpLineWork
open private LineFlow.pick LineFlow.grow from Multiflow.Algorithm.LineMetrics.DoubleCliqueOrientTrails
open private LineFlow.orderedFinder from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private SignReader.extract from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private RoundedSignWork.driveAt from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSignWork
set_option maxRecDepth 1000000

/-- These price coefficients are closed numerical constants. The compiled
declarations accept no solver inputs, and their values fit the stated cap. -/
private def fixed := [``RoundedTwoPole.coefficient,``RoundedSharpWork.broad,``RoundedSharpWork.narrow,
  ``RoundedSharpWork.pathCoefficient,``RoundedSharpWork.coefficient]
example : RoundedSharpWork.coefficient.size≤1024 ∧ RoundedSharpWork.pathCoefficient.size≤1024 ∧
    RoundedSharpWork.broad.size≤1024 ∧ RoundedSharpWork.narrow.size≤1024 ∧
    RoundedTwoPole.coefficient.size≤1024 := by
  repeat' apply And.intro
  all_goals apply Nat.size_le.mpr; decide +kernel

private def check (env : Environment) (root : Name) (cut required : List Name) : CommandElabM Unit := do
  let forbidden := fields ++ [``Rat.normalize,``Rat.divInt,``Int.pow,``Nat.shiftLeft,``Nat.factorial,
    ``LineFlow.decomposeCounts,``LineFlow.orderedFinder,``LineFlow.roundCounts,``SmallPartCapacity.solveGeneral,
    ``SmallPartCapacity.solveEuler,``RoundedSharpSpectrum.euler,``RoundedSharpSpectrum.general,``RoundedSharpSpectrum.oracle]
  let mut todo : List (Name × List Name) := [(root,[])]
  let mut seen : NameSet := {}
  let mut stops : NameSet := {}
  while !todo.isEmpty do
    let (f,parents)::rest := todo | break
    todo := rest
    if seen.contains f then continue
    seen := seen.insert f
    let path := f::parents
    if fixed.contains f then
      let some ir := IR.findEnvDecl env f | throwError "Missing coefficient {f}"
      unless ir.params.isEmpty do throwError "Coefficient {f} depends on runtime input"
      continue
    if forbidden.any (fun name => belongs name f) then
      throwError "Uncovered arithmetic or legacy call under {root}: {String.intercalate " → " (path.reverse.map toString)}"
    if let some name := cut.find? (fun name => belongs name f) then
      stops := stops.insert name
      continue
    let some ir := IR.findEnvDecl env f | throwError "Missing IR for {f}"
    let calls := (IR.collectUsedDecls env ir).toList
    if calls.any (belongs ``Nat.pow) then
      let .fdecl _ _ _ body _ := ir | throwError "Missing power caller {f}"
      -- The switch setup also charges a literal cubic graph-size budget.
      let allow (n : ℕ) := n==2 || (n==3 && belongs ``StockLanes.SwitchFrame.prepare f)
      try checkPowers allow f {} body catch err =>
        throwError "{err.toMessageData} on {String.intercalate " → " (path.reverse.map toString)}"
    todo := (calls.filter (fun g => !belongs ``Nat.pow g)).map (fun g => (g,path)) ++ todo
  for name in required do
    unless stops.contains name do throwError "Missing {name} from {root}; observed {stops.toList}"
  logInfo m!"{root}: checked {seen.size} declarations; reached {stops.toList}"

run_cmd do
  let env ← getEnv
  let line := [``LineFlow.numeratorRead,``LineFlow.oddOrientationWithWork,``ReverseSupport.decompose,``GridPeelWork.traceOps]
  check env ``LineFlow.roundCountsWithWork line line
  check env ``LineFlow.numeratorRead [``LineFlow.incidence] [``LineFlow.incidence]
  check env ``LineFlow.incidence [] []
  check env ``LineFlow.oddOrientationWithWork [``LineFlow.orientEdgesWithWork] [``LineFlow.orientEdgesWithWork]
  check env ``LineFlow.orientEdgesWithWork [``LineFlow.grow] [``LineFlow.grow]
  check env ``LineFlow.grow [``LineFlow.pick] [``LineFlow.pick]
  check env ``LineFlow.pick [] []
  check env ``ReverseSupport.decompose [``LineFlow.peelWith,``ReverseSupport.finder] [``LineFlow.peelWith,``ReverseSupport.finder]
  check env ``LineFlow.peelWith [] []
  check env ``ReverseSupport.finder [``ReverseSupport.findPath] [``ReverseSupport.findPath]
  check env ``ReverseSupport.findPath [] []
  check env ``GridPeelWork.traceOps [] []
  check env ``SharpPaddingWork.pull [``SharpPaddingWork.rows] [``SharpPaddingWork.rows]
  check env ``SharpPaddingWork.rows [] []
  check env ``SharpPaddingWork.singleton [] []
  check env ``SharpPaddingWork.exchange [] []
  let price := [``RoundedScalar.report]
  check env ``RoundedTwoPoleUnit.unit price price
  check env ``RoundedTwoPoleUnit.solver [``RoundedTwoPoleUnit.unit] [``RoundedTwoPoleUnit.unit]
  check env ``RoundedTwoPole.entries [``GeneratorChannels.preparedUnitPiece,``RoundedTwoPoleUnit.solver]
    [``GeneratorChannels.preparedUnitPiece,``RoundedTwoPoleUnit.solver]
  check env ``GeneratorChannels.preparedUnitPiece [] []
  check env ``RoundedTwoPole.assemble [``RoundedTwoPole.entries,``GeneratorAssembly.WeightedOutput.join]
    [``RoundedTwoPole.entries,``GeneratorAssembly.WeightedOutput.join]
  check env ``GeneratorAssembly.WeightedOutput.join [] []
  let opening := [``RoundedPriceLedger.solve,``RoundedSolveWork.atLabel]
  check env ``RoundedTwoPole.certificate opening opening
  let cone := [``CapacityReduction.Fractional.price,``CapacityReduction.frameReport,``CapacityRays.coneRun]
  check env ``SparseCapacityReduction.prepareCone cone cone
  let finish := [``RoundedTwoPole.assemble,``SparseCapacityReduction.prepareCone] ++ cone
  check env ``RoundedTwoPole.finish finish [``RoundedTwoPole.assemble,``SparseCapacityReduction.prepareCone,
    ``CapacityReduction.frameReport,``CapacityReduction.Fractional.price]
  let sharp := [``RoundedTwoPole.certificate,``RoundedTwoPole.finish]
  check env ``RoundedTwoPole.euler sharp sharp
  check env ``RoundedTwoPole.general [``RoundedTwoPole.euler] [``RoundedTwoPole.euler]

run_cmd do
  let env ← getEnv
  let recover := [``RoundedSignWork.solveRhs,``CompactBasisWeights.encode,``CompactBasisRead.certified]
  check env ``RoundedSolveWork.atLabel recover recover
  let ledger := [``RawStepWork.solve,``RoundedPriceLedger.oracle]
  check env ``RoundedPriceLedger.solve ledger ledger
  let masks := [``SharpPaddingWork.pull,``SharpPaddingWork.singleton,``SharpPaddingWork.exchange]
  check env ``SharpArityWork.solveSmall masks masks

run_cmd do
  let env ← getEnv
  let sign := [``SignReader.signedAnchor,``SignReader.extract,``RepairSchedule.scaleWork,``RoundedSignWork.driveAt]
  check env ``RoundedSignWork.solveRhs sign [``SignReader.extract,``RoundedSignWork.driveAt]

run_cmd do
  let env ← getEnv
  let query := [``SparseNewton.rows,``RoundedGridReply.extraction,``SparseNewton.Barrier.RoundedWork.meshOps,``SparseValue.objectiveVector]
  check env ``RoundedPriceLedger.oracle query [``SparseNewton.rows,``RoundedGridReply.extraction,``SparseNewton.Barrier.RoundedWork.meshOps]
  -- MultiplierExecutionWrites.compilation_registers bounds both endpoint offsets
  -- and the stored row differences. The bound holds before any Newton call.
  let bounds := [``SparseNewton.edgeRow,``Multiflow.AlgorithmArithmeticSparse.upper,``Multiflow.AlgorithmArithmeticSparse.lower]
  check env ``SparseNewton.rows bounds [``SparseNewton.edgeRow,``Multiflow.AlgorithmArithmeticSparse.upper]


run_cmd do
  let env ← getEnv
  let euler := [``SharpArityWork.solveSmall,``RoundedSharpWork.pairEuler,``RoundedSolveWork.euler,``RoundedBitSolver.unit]
  let general := [``SharpArityWork.solveSmall,``RoundedSharpWork.pairGeneral,``LineFlow.measured,``RoundedSolveWork.general,``RoundedBitSolver.unit]
  check env ``RoundedSharpWork.eulerRows euler euler
  check env ``RoundedSharpWork.generalRows general general

run_cmd do
  let env ← getEnv
  let eu := [``SharpArityWork.solveSmall,``RoundedSharpWork.pairEuler]
  let ge := [``SharpArityWork.solveSmall,``RoundedSharpWork.pairGeneral]
  check env ``RoundedSharpWork.smallEuler eu eu
  check env ``RoundedSharpWork.smallHalf ge ge
  check env ``RoundedSharpWork.pairEuler [``RoundedTwoPole.euler] [``RoundedTwoPole.euler]
  check env ``RoundedSharpWork.pairGeneral [``RoundedTwoPole.general] [``RoundedTwoPole.general]

run_cmd do
  let env ← getEnv
  let opened := [``RoundedPriceLedger.solve]
  check env ``RoundedDualOutput.solve opened opened
  check env ``RoundedSharpWork.finish [``RoundedDualOutput.solve] [``RoundedDualOutput.solve]
  let euOut := [``RoundedSharpWork.eulerRows,``RoundedSharpWork.finish]
  let geOut := [``RoundedSharpWork.generalRows,``RoundedSharpWork.finish]
  check env ``RoundedSharpWork.euler euOut euOut
  check env ``RoundedSharpWork.general geOut geOut

end Multiflow.DoubleClique.RoundedSharpCoverage
