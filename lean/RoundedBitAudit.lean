import RoundedCertifiedOutput
import RoundedSharpSpectrum
import Multiflow.Algorithm.Certificates.DoubleCliqueExecutableSpectrum
import Lean.Compiler.IR.EmitUtil
import Lean.Util.CollectAxioms

/-! Follow the compiler's direct and partially applied calls from each public
solver. The release solver serves as a positive control for the old pricing
and repair routines. -/
namespace Multiflow.DoubleClique.RoundedBitAudit

open Lean Elab Command OptimizedPricing
set_option maxRecDepth 1000000
open private loop from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private runSparse from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne

private def reachable (env : Environment) (root : Name) : CommandElabM NameSet := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some body := IR.findEnvDecl env name
      | throwError "Missing compiler IR for {name} while checking {root}"
    todo := (IR.collectUsedDecls env body).toList ++ todo
  return seen

private def containsCall (seen : NameSet) (callee : Name) : Bool :=
  seen.toList.any fun name => (privateToUserName callee).isPrefixOf (privateToUserName name)

private def arithmeticSites (env : Environment) (calls : NameSet) : List (Name × Name) := Id.run do
  let primitives := [``Rat.add, ``Rat.sub, ``Rat.mul, ``Rat.div, ``Rat.neg, ``Rat.inv]
  let mut result := []
  for n in calls.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let md := env.header.moduleNames[idx.toNat]!
    unless (`Multiflow).isPrefixOf md || (`Multiflow).isPrefixOf (privateToUserName n) ||
        md.toString.startsWith "Rounded" ||
        [`AlgorithmFinal, `AlgorithmMixedSharp, `FixedTriangleDecision,
         `DoubleTriangleScoreWidths].contains md do
      continue
    let some body := IR.findEnvDecl env n | continue
    let used := IR.collectUsedDecls env body
    if primitives.any used.contains then result := (md,n) :: result
  return result

run_cmd do
  let env ← getEnv
  let forbidden := #[``BoundedQuery.runPrices, ``SparseNewton.Prepared.pricePoint,
    ``loop, ``SparseNewton.Barrier.Schedule.pricePoint, ``SparseNewton.Barrier.Schedule.run,
    ``BoundedQuery.scalarReport, ``BoundedMultipliers.solveReport, ``OriginalPrimalPricing.prices,
    ``StrongOriginalBackend.atStoredLabel, ``StrongFeasibility.sparseRhs, ``RepairTrial.sparse,
    ``runSparse]
  let required := #[``RoundedGridReply.measuredOriginal, ``RoundedGridReply.extraction,
    ``RoundedPriceCertificate.measuredSolve, ``RoundedScalar.report,
    ``SparseNewton.Barrier.RoundedWork.pricePoint, ``RepairComparisonGrid.repairAuxiliary,
    ``RepairComparisonGrid.phase, ``Island.RoundedMixed.solve]
  let initialCalls ← reachable env ``RoundedGridReply.original
  for callee in #[``RoundedGridReply.measuredOriginal, ``RoundedGridReply.extraction,
      ``RoundedPriceCertificate.measuredSolve] do
    unless containsCall initialCalls callee do
      throwError "Opening price search does not reach {callee}"
  let certCalls ← reachable env ``RoundedPriceCertificate.solve
  for callee in #[``SparseNewton.Barrier.RoundedWork.pricePoint,
      ``BoundedMultipliers.scaleWork, ``BoundedMultipliers.weightsWork] do
    unless containsCall certCalls callee do
      throwError "Opening price certificate does not reach {callee}"
  if containsCall certCalls ``SparseNewton.Barrier.RoundedSchedule.pricePoint then
    throwError "Opening price certificate still reaches the unmetered Newton run"
  let control := ``AlgorithmFinal.generalStrongReport
  let seen ← reachable env control
  let retiredCenterCalls := #[`Multiflow.DoubleClique.Island.RoundedCanonicalLeaf.closedCanonical,
    `Multiflow.DoubleClique.Island.BridgeArchiveLeaf.closedCanonical,
    `Multiflow.DoubleClique.Island.CanonicalGridLeaf.attempt]
  -- The archived and costed component dispatchers all rule out a simultaneous
  -- midpoint and bridge miss. Check their executable paths and public callers.
  for component in #[``Island.RoundedMixed.localRowsWithCalls, ``Island.CompressedEmpty.solveDeferred,
      ``Island.BridgeArchiveLeaf.classifiedEmpty, ``Island.ArchivedFrozenLeaf.emptyConnected,
      ``AlgorithmFinal.solveEulerStrong, ``AlgorithmFinal.solveGeneralStrong] do
    let componentCalls ← reachable env component
    for callee in retiredCenterCalls do
      if containsCall componentCalls callee then throwError "{component} reaches retired center solver {callee}"
  for callee in retiredCenterCalls do
    if containsCall seen callee then throwError "{control} reaches retired center solver {callee}"
  for name in #[``BoundedQuery.runPrices, ``SparseNewton.Prepared.pricePoint,
      ``RepairTrial.sparse, ``runSparse] do
    unless containsCall seen name do
      throwError "Release control {control} failed to reach {name}"
  for root in #[``RoundedBitSolver.euler, ``RoundedBitSolver.general,
      ``RoundedCertifiedOutput.euler, ``RoundedCertifiedOutput.general,
      ``RoundedSharpSpectrum.euler, ``RoundedSharpSpectrum.general] do
    let seen ← reachable env root
    for name in forbidden ++ retiredCenterCalls do
      if containsCall seen name then
        throwError "{root} reaches the old routine {name}"
    for name in required do
      unless containsCall seen name do
        throwError "{root} does not reach {name}"
    let sites := arithmeticSites env seen
    let mods := sites.foldl (fun (acc : NameSet) site => acc.insert site.1) {}
    logInfo m!"Checked {seen.size} compiled declarations reachable from {root}. Direct project callers of rational field operations: {sites.length} in {mods.size} modules."
    if (← IO.getEnv "MULTIFLOW_LIST_RATIONAL_SITES") == some "1" then
      for (md,n) in sites do logInfo m!"{md}  {n}"

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[``RoundedBitSolver.euler, ``RoundedBitSolver.general,
      ``RoundedBitSolver.euler_spec, ``RoundedBitSolver.general_spec,
      ``RoundedBitSolver.general_rows_from_rounded_price,
      ``RoundedCertifiedOutput.euler, ``RoundedCertifiedOutput.general,
      ``RoundedCertifiedOutput.euler_rows, ``RoundedCertifiedOutput.general_rows] do
    let dependencies ← collectAxioms root
    unless dependencies.all allowed.contains do
      throwError "Unexpected axioms in {root}: {dependencies}"

end Multiflow.DoubleClique.RoundedBitAudit
