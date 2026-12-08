import RoundedBitCoverage
import Lean.Util.CollectAxioms
/-! Search the compiled recursive entries down to their actual scalar price callback.
A new direct rational operation outside the callback reports the full call path.
This check covers the compiler's named edges. -/
namespace Multiflow.DoubleClique.RoundedLeafCoverage
open Lean Elab Command Island OptimizedPricing
open private belongs from RoundedBitCoverage
set_option maxRecDepth 1000000
/-- Inspect the binding of the exponent at each actual call. Partial
applications of the power function have no established exponent here. -/
private partial def checkPowers (allow : ℕ → Bool) (owner : Name) (two : IR.VarIdSet) (body : IR.FnBody) : CommandElabM Unit := do
  match body with
  | .vdecl x _ e rest =>
    let next := two.erase x
    match e with
    | .lit (.num n) => checkPowers allow owner (if allow n then next.insert x else next) rest
    | .fap f args =>
      if belongs ``Nat.pow f then
        let some (IR.Arg.var y) := args[1]? | throwError "Missing exponent in {owner}"
        unless f == ``Nat.pow && args.size == 2 && two.contains y do
          throwError "Unbounded exponent in {owner}: {e}"
      checkPowers allow owner next rest
    | .pap f _ =>
      if belongs ``Nat.pow f then throwError "Untracked power closure in {owner}"
      checkPowers allow owner next rest
    | _ => checkPowers allow owner next rest
  | .jdecl _ xs code rest =>
    checkPowers allow owner (xs.foldl (fun s x => s.erase x.x) two) code
    checkPowers allow owner two rest
  | .case _ _ _ alts =>
    for alt in alts do
      match alt with
      | .ctor _ arm | .default arm => checkPowers allow owner two arm
  | .ret _ | .jmp _ _ | .unreachable => pure ()
  | code => checkPowers allow owner two code.body

private def checkSquares := checkPowers fun n => n==2

/- Exercise both sides of the audit on the same IR fragment. -/
run_cmd do
  let power (k : ℕ) := IR.FnBody.vdecl ⟨1⟩ .object (.lit (.num k))
    (.vdecl ⟨2⟩ .object (.fap ``Nat.pow #[.var ⟨0⟩,.var ⟨1⟩]) (.ret (.var ⟨2⟩)))
  checkSquares `square {} (power 2)
  let accepted ← try
    checkSquares `cube {} (power 3)
    pure true
  catch _ => pure false
  if accepted then throwError "The exponent audit admitted a cube"

private def inspect (env : Environment) (root : Name) (cuts : List Name) : CommandElabM Unit := do
  let rat := [``Rat.add, ``Rat.sub, ``Rat.mul, ``Rat.div, ``Rat.neg, ``Rat.inv, ``Rat.blt]
  let nat := [``Nat.pow, ``Nat.shiftLeft, ``Nat.factorial, ``Int.pow, ``Rat.normalize, ``Rat.divInt]
  let mut todo : List (Name × List Name) := [(root,[])]
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  let mut frontier : NameSet := {}
  while !todo.isEmpty do
    let (name,path)::q := todo | break
    todo := q
    if seen.contains name then continue
    seen := seen.insert name
    let parents := name::path
    if let some target := (rat++nat).find? (fun n => belongs n name) then
      unless target == ``Nat.pow do
        throwError "Unexpected numeric operation {target} under {root} via {String.intercalate " → " (parents.reverse.map toString)}"
      hits := hits.insert target
      continue
    if let some stop := cuts.find? (fun n => belongs n name) then
      frontier := frontier.insert stop
      continue
    let some ir := IR.findEnvDecl env name | throwError "missing {name}"
    let calls := (IR.collectUsedDecls env ir).toList
    if calls.any (belongs ``Nat.pow) then
      let .fdecl _ _ _ body _ := ir | throwError "Missing power-using body in {name}"
      checkSquares name {} body
    todo := calls.map (fun n => (n,parents)) ++ todo
  unless frontier.contains ``RoundedScalar.report && hits.contains ``Nat.pow do
    throwError "Expected scalar call and integer power were absent under {root}"
  logInfo m!"{root} scanned {seen.size} stages {frontier.toList}, arithmetic {hits.toList}"
run_cmd do
  let env ← getEnv
  for root in [``RoundedMidpointLeaf.solveHit,``RoundedRichBridge.ofIntervals,
      ``RoundedFrozenPhysical.read,``RoundedBridge.cutRowsWithCalls,``RoundedMixed.localRowsWithCalls,``RoundedMixed.emptyRowsWithCalls,
      ``RoundedRankedWarm.run,``RoundedMixed.frameLeaves,``RoundedMixed.solve] do
    inspect env root [``RoundedScalar.report]

/- The bridge-miss proof is erased from compiler IR. Check its use in the
kernel declarations, alongside the midpoint and bridge branches. -/
run_cmd do
  let env ← getEnv
  for (root, branches) in [
      (``RoundedMixed.localRowsWithCalls, [``RoundedMidpointLeaf.solveHit, ``RoundedBridge.cutRowsWithCalls]),
      (``BridgeArchiveLeaf.classifiedEmpty, [``MidpointLeafWork.solveHit, ``BridgeMassOrder.ofCut]),
      (``ArchivedFrozenLeaf.emptyConnected, [``PositiveCenterResidual.impossible_of_nonempty_parts]),
      (``CompressedEmpty.solveDeferred, [])] do
    let (_, used) := ((CollectAxioms.collect root).run env).run {}
    for name in ``BridgeArchiveLeaf.no_center_after_miss :: branches do
      unless used.visited.contains name do
        throwError "The component dispatcher {root} lost {name}"
end Multiflow.DoubleClique.RoundedLeafCoverage
