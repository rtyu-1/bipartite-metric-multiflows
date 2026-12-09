import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeStep
import Multiflow.Algorithm.Recursion.DoubleCliqueGateBridgeDebit

/-! At a selected bridge the mixed unit solver recurses on strictly smaller
tagged shores. Retain the original score, queue and path restoration, while
passing each child's measured charge back to the rounded gate test. -/
namespace Multiflow.DoubleClique.Island.RoundedBridge
open AlgorithmArithmeticSparse OptimizedPricing BridgeRepair BridgeRouting BridgeSew BridgePacketRead
open BridgeMassOrder BridgeTreeCredit MixedTreeCredit GeneratorAssembly PersistentForkLoop
open BridgeGateQueue (Seed)
open private shape scope score_eq even_of from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateCall
variable {n m : ℕ} {G : Network n m}

abbrev Solver (rank queue : ℕ) :=
  ∀ {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b) (z : Fin J.nE→ℕ),
    UnitFour J z → (∀j,z j=1) → (seed : Seed (by omega : 0<a) (by omega : 0<b) J z) →
    score J z=rank → 1+J.nV+11*J.nE≤20*(rank+1) → seed.vs.length≤queue →
    Work (UnitCleanup.Rows J z 2)


/-- Retained capacities are physically unit, so the child gets a constant
capacity function at all its subsequent queries. -/
private def unit {rank queue : ℕ} (solve : Solver rank queue) : Solver rank queue := by
  intro a b ha hb J z normal one seed rankEq room pending
  have eq : z=(fun _ => 1) := funext one
  subst z
  exact solve ha hb J (fun _ => 1) normal one seed rankEq room pending

section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
local notation "w" => gateVertex (G:=G) cut.edge g
local notation "H" => child G w t
local notation "d" => capacity stock cut.edge cut.side w t

private def childRun (rank queue : ℕ) (rankEq : score H d=rank)
    (start : ∀ (T : LiveCore.View H d),T=(LiveCore.prepare H d).value →
      ∀ (U : ActiveTerminals.View T.graph) (hr : 0<U.red) (hb : 0<U.blue),
      {seed : Seed hr hb U.graph T.capacity // U.graph.nV≤2*rank+6 → seed.vs.length≤queue})
    (solve : Solver rank queue) :
    Work (Table H d) := by
  let prep := LiveCore.prepare H d
  let T := prep.value
  let roots := ActiveTerminals.prepare T.graph 3 3
  let U := roots.value
  have lo : 3≤U.red ∧ 3≤U.blue := by
    simpa only [Nat.min_eq_left hn,Nat.min_eq_left hm] using ActiveTerminals.part_bounds T.graph 3 3
  have shape := shape stock normal one cut g t T
  have norm := U.normal T.capacity shape.1
  have sz : score U.graph T.capacity=rank := (score_eq T U).trans rankEq
  have width : U.graph.nV≤2*T.graph.nE+6 := by
    simpa only [Nat.add_assoc] using ActiveTerminals.size_bound T.graph 3 3
  have room := scope U shape.2 width sz
  let initial := start T rfl U (by omega) (by omega)
  let out := unit solve lo.1 lo.2 U.graph T.capacity norm shape.2 initial.val sz room.1 (initial.property room.2)
  let paths := out.value.paths
  let recovered := T.recover (by omega) (by omega) (U.recover T.capacity ⟨paths,out.value.optimal⟩)
  let restore := 6*(paths.length+(paths.map fun z => z.1.steps.length).sum)
  let setup := prep.ops+roots.ops+8*(G.nE+1)*(n+m+1)+U.graph.nV+2
  exact ⟨recovered,setup+out.ops+restore⟩
end
section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock={SaturatedCenter.pin G})
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool)
local notation "bank" => bankCapacity stock cut.edge cut.side
local notation "gate" => gateVertex (G:=G) cut.edge
local notation "tagGraph" => fun k t => child G (gate k) t
local notation "supply" => fun k t => capacity stock cut.edge cut.side (gate k) t

private def smallRun (rank : ℕ) (rankEq : ∀t,score (tagGraph g t) (supply g t)=rank)
    (solve : Solver rank (2*rank+6)) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank g),f.val (gate g)=natural t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank g)+2) :=
  childRun hn hm stock normal one cut g t rank (2*rank+6) (rankEq t)
    (fun T _ U hr hb => ⟨BridgeGateQueue.small (by omega) (by omega) stock (even_of stock normal) nd single one cut g t
      price billEq free T U hr hb,fun width => by simpa only [BridgeGateQueue.small,List.length_finRange] using width⟩) solve

private def largeRun (grid : EulerBound n m 2) (rank : ℕ) (rankEq : ∀t,score (tagGraph (!g) t) (supply (!g) t)=rank)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G stock [])
    (solve : Solver rank 1) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank (!g)),f.val (gate (!g))=natural t)
    (permit : BridgeRichPermit.Permit stock (bank g) (bank (!g)) cut.edge g t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank (!g))+2) :=
  childRun hn hm stock normal one cut (!g) t rank 1 (rankEq t)
    (fun T prep U hr hb => ⟨BridgeGateQueue.large (by omega) (by omega) stock (even_of stock normal) nd single one cut g t grid
      price billEq free permit closed T prep U hr hb,fun _ => le_rfl⟩) solve

end


/-- Only the two strictly smaller shores enter the recursive callback.
Every returned physical row has positive multiplicity. -/
def cutRowsWithCalls (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (next : ∀ rank,rank<score G c → ∀ q,Solver rank q) : BridgeCallbackVisits.Receipt n m (UnitCleanup.Rows G c 2) := by
  let scan := scores c cut.edge cut.side
  let g := first scan.value
  let part (h : Bool) := if h then scan.value.2 else scan.value.1
  let s := part g
  let t := part (!g)
  have order := physical_split (by omega : 0<n) c nd cut (one _)
  change s≤t ∧ s+t+1=score G c at order
  let small (u : Terminal n m) f p h := smallRun hn hm c normal nd single one cut g s
    (fun v => (shore_score_eq c cut g v).symm)
    (next s (by omega) (2*s+6)) u f p h
  let large (u : Terminal n m) f permit p h := largeRun hn hm c normal nd single one cut g grid t
    (fun v => (shore_score_eq c cut (!g) v).symm) closed
    (next t (by omega) 1) u f permit p h
  have even : InnerEuler G c := by intro v h; rw [normal.2 v h];decide
  let left : 2≤n := by omega
  let right : 2≤m := by omega
  let report := RoundedBridge.measuredWithCalls left right c nd even single one conn cut g small large
  let checked := report.val.certify (fun table => BridgePacketUnits.Units table.val) report.property
  exact checked.restore (fun table => ⟨table.val.val,table.val.property,fun z mem =>
    (by decide : 0<1).trans_le (table.property z mem).symm.le⟩) scan.ops

def cutRows (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (next : ∀ rank,rank<score G c → ∀ q,Solver rank q) : Work (UnitCleanup.Rows G c 2) :=
  (cutRowsWithCalls hn hm grid c normal nd single one conn cut closed next).actual

theorem cutRows_calls (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (next : ∀ rank,rank<score G c → ∀ q,Solver rank q) (fee : BridgeCallbackVisits.Call n m → ℕ) :
    let visits := cutRowsWithCalls hn hm grid c normal nd single one conn cut closed next
    let actual := cutRows hn hm grid c normal nd single one conn cut closed next
    (visits.observed fee).value=actual.value ∧ (visits.observed fee).ops=actual.ops+(visits.calls.map fee).sum :=
  (cutRowsWithCalls hn hm grid c normal nd single one conn cut closed next).agrees fee

end Multiflow.DoubleClique.Island.RoundedBridge
