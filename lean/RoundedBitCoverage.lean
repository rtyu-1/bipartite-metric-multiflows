import RoundedBitSolver
import Lean.Compiler.IR.EmitUtil

/-! A separator in the compiled call graph of the rounded solver. Remove
the listed algorithm routines and their compiler-generated children, and
look for a surviving path from either entry to a rational field operation.
An uncovered path is reported with every intermediate declaration.

Edges come from IR.collectUsedDecls (named direct calls, partial applications
and named initializers). An indirect invocation of a closure does not identify its dynamic
target. Structural reads and inlined rational constructors need their own
value bounds. A cut supplies neither an execution trace for a solver input
nor a bound on the arithmetic performed inside its vertices. -/
namespace Karzanov.DoubleClique.RoundedBitCoverage

open Lean Elab Command OptimizedPricing
open Karzanov.AlgorithmArithmetic.InitialBox.Physical
open private fillAxes from Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis
open private locate from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private weightedPiece from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private IntegerReply.join from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueIntegerReply
open private RawStepWork.run from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
set_option maxRecDepth 1000000

private def fields : List Name :=
  [``Rat.add, ``Rat.sub, ``Rat.mul, ``Rat.div, ``Rat.neg, ``Rat.inv, ``Rat.blt]

/-- The opening projection loop and oracle are passed independently; the
same holds for sign repair and its auxiliary phase, and for generator
preparation and the rounded routines supplied as callbacks. No public
solver entry, general recursion combinator or numeric typeclass is a stop. -/
private def stages : List Name := [
  ``RawStepWork.run, ``RoundedPriceCertificate.measuredSolve, ``RoundedGridReply.extraction,
  ``RepairWithAuxiliary.solveRhs,
  ``RepairComparisonGrid.repairAuxiliary,
  ``CompactBasisWeights.encode, ``CapacityReduction.Fractional.price, ``CapacityReduction.frameReport, ``CapacityRays.coneRun,
  ``RoundedScalar.report, ``Island.RoundedRankedWarm.run, ``Island.RoundedMidpointLeaf.solveHit,
  ``Island.RoundedBridge.cutRows, ``Island.RoundedFrozenPhysical.read,
  ``Island.RoundedCanonicalLeaf.closedCanonical]

/-- Use hierarchical name components. In particular a declaration whose
last component merely starts with a routine's spelling is not a match. -/
private def belongs (base actual : Name) : Bool :=
  (privateToUserName base).isPrefixOf (privateToUserName actual)

private structure Scan where
  visited : NameSet
  frontier : NameSet
  bypass : Option (List Name)

/-- Never expand a cut vertex. The absence of a bypass quantifies over all
paths in the remaining reachable subgraph, including paths to declarations
that are also reachable through one of the removed vertices. -/
private def scan (env : Environment) (root : Name) (stop : List Name) : CommandElabM Scan := do
  let mut todo : List (Name × List Name) := [(root,[])]
  let mut seen : NameSet := {}
  let mut frontier : NameSet := {}
  while !todo.isEmpty do
    let (name,parents) :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let route := name :: parents
    if fields.any (fun op => belongs op name) then
      return ⟨seen,frontier,some route.reverse⟩
    if let some stage := stop.find? (fun stage => belongs stage name) then
      frontier := frontier.insert stage
      continue
    let some body := IR.findEnvDecl env name
      | throwError "No compiler IR on coverage path: {String.intercalate " → " (route.reverse.map toString)}"
    let children := (IR.collectUsedDecls env body).toList
    todo := children.map (fun next => (next,route)) ++ todo
  return ⟨seen,frontier,none⟩

run_cmd do
  let env ← getEnv
  -- Width of the repair grid is computed entirely on natural numbers.
  let clean ← scan env ``RepairComparisonGrid.width []
  if clean.bypass.isSome || clean.frontier.size != 0 then
    throwError "The integer control reached a rational field operation or a cut vertex"
  -- Inspect each wrapper without cutting any outgoing named edge.
  -- preparedUnitPiece invokes its higher-order solver indirectly.
  for tail in [``GridPricing.completeAxes, ``IntegerReply.join, ``CapacityTrim.trimCounted,
      ``GridReweight.attempt, ``CompactBasisRead.certified, ``SparseCoefficients.compactMeasured,
      ``GeneratorChannels.preparedUnitPiece] do
    let downstream ← scan env tail []
    if let some path := downstream.bypass then
      throwError "Named rational operation under {tail}: {String.intercalate " → " (path.map toString)}"
  -- The same real pricing code must expose arithmetic when the cut is empty.
  let price ← scan env ``RoundedPriceCertificate.measuredSolve []
  unless price.bypass.isSome do
    throwError "The uncut rounded certificate exposed no rational field operation"
  -- For the original solver, check the two certificate phases and the
  -- fallback independently. Doing so prevents a pricing cut from hiding
  -- an unclassified rational caller in the recovery or assembly code.
  let pricing := [``RawStepWork.run, ``RoundedPriceCertificate.measuredSolve,
      ``RoundedGridReply.extraction]
  let stored := [``RepairWithAuxiliary.solveRhs, ``CompactBasisWeights.encode]
  let recovered := ``RepairComparisonGrid.repairAuxiliary :: stored
  let fallback := [``CapacityReduction.Fractional.price, ``CapacityReduction.frameReport, ``CapacityRays.coneRun]
  for (name, cuts) in [
      (``fillAxes, [``locate]),
      (``CapacityRays.measuredBasis, [``CapacityRays.pool, ``positiveRows, ``SupportPivot.solve, ``fillAxes]),
      (``CapacityReduction.frameReport,
        [``CapacityReduction.Fractional.price, ``CapacityRays.measuredBasis, ``CapacityRays.measuredStart]),
      (``CapacityRays.coneRun, [``weightedPiece, ``descend]),
      (``CompactBasisWeights.encode,
        [``SupportReduction.reduceWithWork, ``SupportElimination.findDependencyWork, ``GramAnswer.weights]),
      (``RoundedOriginalSolver.atStoredLabelWith, stored),
      (``RoundedOriginalSolver.atLabel, recovered),
      (``RoundedOriginalSolver.certificate, pricing ++ recovered),
      (``RoundedOriginalSolver.finish, fallback),
      (``RoundedOriginalSolver.eulerWith, pricing ++ recovered ++ fallback),
      (``RoundedOriginalSolver.generalWith, pricing ++ recovered ++ fallback)] do
    let part ← scan env name cuts
    if let some path := part.bypass then
      throwError "Uncovered named rational path under {name}: {String.intercalate " → " (path.map toString)}"
    if part.frontier.size == 0 then
      throwError "{name} reached no stage"
    logInfo m!"{name}: {part.visited.size} visited declarations; {part.frontier.size} reached stage families."
  for root in [``RoundedBitSolver.euler, ``RoundedBitSolver.general] do
    let uncut ← scan env root []
    unless uncut.bypass.isSome do
      throwError "{root} exposed no rational field operation with the cut removed"
    let result ← scan env root stages
    if let some path := result.bypass then
      throwError "Uncovered compiled rational path: {String.intercalate " → " (path.map toString)}"
    if result.frontier.size == 0 then
      throwError "{root} reached no algorithm routine in the cut"
    logInfo m!"{root}: the residual graph has {result.visited.size} visited declarations; reached {result.frontier.size} named cut families."

end Karzanov.DoubleClique.RoundedBitCoverage
