import RoundedFixedTriangleExecution
import RoundedBitAudit

/-! Follow the rounded six-demand entry in compiler IR. Check the two modes,
the single compact solve and the identity of the rows consumed by the quota
test and the successful physical restoration. -/
namespace Multiflow.DoubleClique.RoundedFixedTriangleAudit

open Lean Elab Command RoundedFixedTriangle
open private RoundedFixedTriangle.execute from RoundedFixedTriangle
open private FixedTriangleDecision.metric FixedTriangleDecision.score FixedTriangleDecision.capacities
  from FixedTriangleDecision
open private reachable containsCall from RoundedBitAudit
set_option maxRecDepth 1000000

private def body (env : Environment) (name : Name) : CommandElabM (Array IR.Param × IR.FnBody) := do
  let some (.fdecl _ xs _ b _) := IR.findEnvDecl env name | throwError "Missing compiled body {name}"
  return (xs,b)

private partial def bindings (b : IR.FnBody) : List (IR.VarId × IR.Expr) :=
  match b with
  | .vdecl x _ e rest => (x,e)::bindings rest
  | .jdecl _ _ arm rest => bindings arm ++ bindings rest
  | .case _ _ _ alts => alts.toList.flatMap (fun a => bindings a.body)
  | .ret _ | .jmp _ _ | .unreachable => []
  | other => bindings other.body

private def calls (b : IR.FnBody) (f : Name) : List (IR.VarId × Array IR.Arg) :=
  (bindings b).filterMap fun (x,e) => match e with
    | .fap g args | .pap g args => if g == f then some (x,args) else none
    | _ => none

private def one (b : IR.FnBody) (f : Name) : CommandElabM (IR.VarId × Array IR.Arg) := do
  let [call] := calls b f | throwError "Expected one call to {f}, found {(calls b f).length}"
  return call

private def field (b : IR.FnBody) (parent : IR.VarId) (index : ℕ) (argument : Option IR.Arg) : Bool :=
  (bindings b).any fun (x,e) => match e with
    | .proj i source => source == parent && i == index && argument == some (.var x)
    | _ => false

private partial def firstCase (b : IR.FnBody) : CommandElabM (IR.VarId × Array IR.Alt) := do
  match b with
  | .case _ x _ alts => return (x,alts)
  | .ret _ | .jmp _ _ | .unreachable | .jdecl .. => throwError "Expected a decision branch"
  | rest => firstCase rest.body

private def arm (alts : Array IR.Alt) (constructor : Name) : CommandElabM IR.FnBody := do
  for a in alts do
    if let .ctor ci b := a then
      if ci.name == constructor then return b
  throwError "Missing decision arm {constructor}"

run_cmd do
  let env ← getEnv
  let (_,entry) ← body env ``solveRationalWithWork
  let (routing,_) ← one entry ``solveWithWork
  let (_,finishArgs) ← one entry ``finishRational
  unless finishArgs.back? == some (.var routing) do throwError "Rational output discarded its solver result"

  let (_,solve) ← body env ``solveWithWork
  let (table,_) ← one solve ``FixedTriangleDecision.capacities
  let (compact,compactArgs) ← one solve ``backend
  let (prepared,_) ← one solve ``Island.ActiveTerminals.prepare
  let (_,executeArgs) ← one solve ``RoundedFixedTriangle.execute
  let captured := (bindings solve).any fun (x,e) => match e with
    | .pap _ args => args == #[.var table] && compactArgs[5]? == some (.var x) &&
        executeArgs[4]? == some (.var x)
    | _ => false
  unless captured do throwError "Capacity reads must share the materialized augmented table"
  unless field solve prepared 0 compactArgs[2]? && executeArgs[2]? == some (.var prepared) && executeArgs.back? == some (.var compact) do
    throwError "Quota check must receive the same prepared graph and compact solver result"

  let (_,dispatch) ← body env ``backend
  let (_,modes) ← firstCase dispatch
  for (tag,selected,other) in [(``FixedTriangleDecision.Mode.general,``RoundedSharpWork.general,``RoundedSharpWork.euler),
      (``FixedTriangleDecision.Mode.euler,``RoundedSharpWork.euler,``RoundedSharpWork.general)] do
    let branch ← arm modes tag
    let _ ← one branch selected
    unless (calls branch other).isEmpty do throwError "{tag} also invokes {other}"

  let (params,check) ← body env ``RoundedFixedTriangle.execute
  let rowReport := params.back!.x
  let (score,scoreArgs) ← one check ``FixedTriangleDecision.score
  let (quota,quotaArgs) ← one check ``passes
  unless field check rowReport 0 scoreArgs.back? && field check score 0 quotaArgs.back? do
    throwError "Quota check must score the returned rows and consume that score"
  let (tested,outcomes) ← firstCase check
  unless tested == quota do throwError "Recovery is not guarded by the quota result"
  let yes ← arm outcomes ``Bool.true
  let no ← arm outcomes ``Bool.false
  let (_,recoverArgs) ← one yes ``recover
  unless recoverArgs[5]? == some (.var rowReport) && (calls no ``recover).isEmpty do
    throwError "Exactly the successful arm must restore the scored report"

  let (ps,recovery) ← body env ``recover
  let (restored,restoreArgs) ← one recovery ``Island.ActiveTerminals.View.restoreWithWork
  let (physical,physicalArgs) ← one recovery ``Multiflow.DoubleTrianglePhysicalRouting.prepareOriginal
  let (_,shortenArgs) ← one recovery ``Multiflow.AlgorithmFlow.PhysicalPeel.shorten
  unless field recovery ps[5]!.x 0 restoreArgs.back? && field recovery restored 0 physicalArgs[3]? &&
      field recovery physical 0 shortenArgs.back? do
    throwError "Expected returned rows, restored physical paths, then path shortening"

  let legacy := [``FixedTriangleDecision.metric,``ClassifiedOriginal.PositiveArity.general,
    ``ClassifiedOriginal.PositiveArity.euler,``OptimizedPricing.BoundedQuery.runPrices]
  let control ← reachable env ``FixedTriangleDecision.solveWithWork
  let newEntry ← reachable env ``solveRationalWithWork
  for name in legacy do
    unless containsCall control name do throwError "Legacy positive control did not reach {name}"
    if containsCall newEntry name then throwError "Rounded six-demand entry reaches {name}"
  for name in [``AlgorithmFinal.generalStrongReport,``AlgorithmFinal.eulerStrongReport] do
    if containsCall newEntry name then throwError "Rounded six-demand entry reaches {name}"
  for name in [``RoundedSharpWork.general,``RoundedSharpWork.euler,``decode,``Rat.div] do
    unless containsCall newEntry name do throwError "Rounded six-demand entry lost {name}"
  let post ← reachable env ``RoundedFixedTriangle.execute
  for name in [``backend,``RoundedSharpWork.general,``RoundedSharpWork.euler] do
    if containsCall post name then throwError "Postprocessing repeats the solver {name}"
  logInfo m!"Checked mode dispatch, one compact solve, quota dataflow, guarded restoration and rational decoding across {newEntry.size} compiled declarations."

run_cmd do
  let env ← getEnv
  let roots := [``solveRationalWithWork, ``rational_iff, ``rational_isBigO,
    ``RoundedFixedTriangleExecution.original]
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := state.axioms.filter fun ax => !(allowed.contains ax)
  unless unexpected.isEmpty do throwError "Unexpected six-demand axioms: {unexpected}"
  logInfo m!"Six-demand solver, complexity and bit-width axioms: {state.axioms.qsort Name.lt}"

end Multiflow.DoubleClique.RoundedFixedTriangleAudit
