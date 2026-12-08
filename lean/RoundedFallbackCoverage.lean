import RoundedBitCoverage
import Multiflow.Complexity.Registers.DoubleCliqueDenseColumnExecution

/-! Audit the named rational field calls inside the physical initializer, the
compact cofactor writer, and the descending and returning cone frames. The
CG matrix callback is checked separately since its call site is higher order. -/
namespace Multiflow.DoubleClique.RoundedFallbackCoverage

open Lean Elab Command
open Multiflow.Algorithm.ArithmeticCone hiding descend
open private weightedPiece from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open Multiflow.Algorithm.ArithmeticDivision
open private eliminateRows trailing firstPivot from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
open private smooth from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox
open private estimate from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier
open private solveColumn fastAdj from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFrame
open private multiply unitSolve from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private belongs fields from RoundedBitCoverage
open private divisions next advance from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParity
open private digit from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivision

set_option maxRecDepth 1000000

private def check (env : Environment) (root : Name) (stages allowed : List Name) : CommandElabM Unit := do
  let mut todo : List (Name × List Name) := [(root,[])]
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let (name,parents)::rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let path := name::parents
    if let some op := fields.find? (fun op => belongs op name) then
      unless allowed.contains op do
        throwError "Unexpected rational operation under {root}: {String.intercalate " → " (path.reverse.map toString)}"
      hits := hits.insert op
      continue
    if let some stage := stages.find? (fun stage => belongs stage name) then
      visited := visited.insert stage
      continue
    let some ir := IR.findEnvDecl env name
      | throwError "Missing IR in {String.intercalate " → " (path.reverse.map toString)}"
    todo := (IR.collectUsedDecls env ir).toList.map (fun n => (n,path)) ++ todo
  for stage in stages do
    unless visited.contains stage do throwError "Expected {stage} under {root}"
  for op in allowed do
    unless hits.contains op do throwError "Expected {op} under {root}"
  logInfo m!"{root}: {seen.size} declarations, {visited.toList}, residual rational operations {hits.toList}."

run_cmd do
  let env ← getEnv
  for (root,stages,allowed) in [
      (``CapacityRays.measuredStart,[``Frame.fastWork,``CapacityRays.CachedParity.prepare],[]),
      (``CapacityRays.CachedParity.prepare,[``divisions,``next],[]),
      (``divisions,[``Multiflow.Algorithm.ArithmeticDivision.signed],[]),
      (``next,[``advance],[]),
      (``advance,[``Multiflow.Algorithm.ArithmeticDivision.signed],[]),
      (``Multiflow.Algorithm.ArithmeticDivision.signed,[``Multiflow.Algorithm.ArithmeticDivision.natural],[]),
      (``Multiflow.Algorithm.ArithmeticDivision.natural,[``Multiflow.Algorithm.ArithmeticDivision.positive],[]),
      (``Multiflow.Algorithm.ArithmeticDivision.positive,[``digit],[]),
      (``Frame.fastWork,[``Multiflow.AlgorithmArithmetic.MinorDet.integer,``fastAdj],[]),
      (``fastAdj,[``solveColumn],[``Rat.mul]),
      (``GramAnswer.weights,[``GramAnswer.cofactors],[]),
      (``GramAnswer.cofactors,[``Multiflow.AlgorithmArithmetic.MinorDet.integer,``unitSolve],[``Rat.mul]),
      (``solveColumn,[``Multiflow.AlgorithmArithmeticCG.solve,``multiply],[]),
      -- Pi.single instantiates a ring dictionary, but only reads zero and one.
      -- DenseColumnExecution.unit_rhs bounds both selector outcomes at one bit.
      (``unitSolve,[``Multiflow.AlgorithmArithmeticCG.solve,``multiply,``Pi.single],[]),
      (``multiply,[],[``Rat.mul,``Rat.add]),
      (``weightedPiece,[],[``Rat.blt]),
      (``descend,[``ShortCone.step,``nextCoords,``liftCoords],[]),
      (``ShortCone.step,[``ShortCone.weights,``scanPivot],[]),
      (``ShortCone.weights,[``Multiflow.Algorithm.ArithmeticDivision.FastMultiplier.rawDirection],[]),
      (``scanPivot,[],[``Rat.div,``Rat.blt]),
      (``FastMultiplier.rawDirection,[``FastMultiplier.run],[]),
      (``FastMultiplier.run,[``estimate,``DyadicCache.search],[]),
      (``DyadicCache.search,[],[``Rat.blt]),
      (``estimate,[``FastFloor.blockBad],[``Rat.add]),
      (``FastFloor.blockBad,[``FastFloor.run],[``Rat.add,``Rat.sub]),
      (``FastFloor.run,[``smooth,``FastFloor.State.advance],[``Rat.add]),
      (``smooth,[],[``Rat.mul,``Rat.div,``Rat.add]),
      (``FastFloor.State.advance,[],[``Rat.mul,``Rat.div,``Rat.add]),
      (``Multiflow.AlgorithmArithmetic.MinorDet.integer,[``eliminateRows],[]),
      (``eliminateRows,[``trailing,``firstPivot],[``Rat.mul,``Rat.neg]),
      (``trailing,[],[``Rat.div,``Rat.mul,``Rat.sub]),
      (``nextCoords,[],[``Rat.div,``Rat.mul,``Rat.sub]),
      (``liftCoords,[],[``Rat.div,``Rat.mul,``Rat.add])] do
    check env root stages allowed

end Multiflow.DoubleClique.RoundedFallbackCoverage
