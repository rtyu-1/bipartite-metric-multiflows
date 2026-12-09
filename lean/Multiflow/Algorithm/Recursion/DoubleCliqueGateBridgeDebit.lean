import Multiflow.Complexity.Recursion.DoubleCliqueWarmBridgeDebit
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedParentPrice
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateCall

/-! Execute one physical bridge using the old score, the two computed
child scores, and recursive continuations with their actual queue caps. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open AlgorithmArithmeticSparse BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeRouting BridgePacketRead
variable {n m : ℕ} {G : Network n m}

private theorem grid_table (grid : EulerBound n m 2) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (one : ∀j,c j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m) :
    Nonempty (BridgeWarmStep.Child c cut g t) := by
  let w := gateVertex (G:=G) cut.edge g
  let v := gateVertex (G:=G) cut.edge (!g)
  have join : G.Joins cut.edge v w := by cases g <;> simp [v,w,gateVertex,Network.Joins]
  have apart : cut.side v≠cut.side w := by cases g <;> simp [v,w,gateVertex,cut.separates,cut.separates.symm]
  have eu : InnerEuler G c := by intro x h;rw [normal.2 x h];decide
  obtain ⟨F,opt,mult⟩ := grid _ _ (child_euler c eu cut.edge v w t join (one _) cut.side apart cut.closed)
  exact ⟨⟨RawPaths.stockCounts 2 F,(RawPaths.interpret_stockCounts (by decide : 0<2) F mult).symm ▸ opt⟩⟩

/-- No fork work is allocated to the opposite shore's old vertices. Both
restoration operations and the two tag-arm traversals are included by the
gate callbacks themselves. The `grid` existence premise is proof-erased. -/
private def checkedCut (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : PersistentForkLoop.Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (firstBudget forkBudget : Unit → ℕ) (root : ℕ) (ceiling : score G c≤root) (room : 1+G.nV+G.nE≤20*(score G c+1))
    (richConstant : richFactor (score G c)+2560*40^2≤(firstBudget ()))
    (bridgeConstant : 2*(parentFactor 40 root+4*882000+1920*40^2+19*(forkBudget ()))≤(firstBudget ()))
    (next : ∀ rank,rank<score G c → ∀ q,BridgeGateQueue.Solver rank q (potential (firstBudget ()) (forkBudget ()) rank q)) :
    {out : Work (Table G c) // BridgePacketUnits.Units out.value.val ∧ out.ops≤(firstBudget ())*(score G c)*localPrice (score G c)} := by
  let scan := scores c cut.edge cut.side
  let g := first scan.value
  let part (h : Bool) := if h then scan.value.2 else scan.value.1
  let s := part g
  let t := part (!g)
  have order := physical_split (by omega : 0<n) c nd cut (one _)
  change s≤t ∧ s+t+1=score G c at order
  let small (u : Terminal n m) f p h := BridgeGateQueue.smallDeferred hn hm c normal nd single one cut g s
    (fun _ => potential (firstBudget ()) (forkBudget ()) s (2*s+6)) (fun v => (shore_score_eq c cut g v).symm)
    (next s (by omega) (2*s+6)) u f p h
  let large (u : Terminal n m) f permit p h := BridgeGateQueue.largeDeferred hn hm c normal nd single one cut g grid t
    (fun _ => potential (firstBudget ()) (forkBudget ()) t 1) (fun v => (shore_score_eq c cut (!g) v).symm) closed
    (next t (by omega) 1) u f permit p h
  let smallSolve : BridgeWarmStep.Small c cut g := fun u f p h => (small u f p h).val
  let largeSolve : BridgeWarmStep.Large c cut g := fun u f a p h => (large u f a p h).val
  have even : InnerEuler G c := by intro v h; rw [normal.2 v h];decide
  let left : 2≤n := by omega
  let right : 2≤m := by omega
  let table := grid_table grid c normal one cut
  let report := BridgeWarmStep.measured left right c nd even single one conn cut g smallSolve largeSolve table
  let answer := report.work
  refine ⟨⟨answer.value,scan.ops+answer.ops⟩,report.units,?_⟩
  let slots := 2+G.nV+G.nE
  have terms : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have entry := BridgeGateQueue.overhead_scope (G:=G) (score G c) room
  have sq : (score G c+1)^2≤localPrice (score G c) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  exact measured_price left right c normal nd even single one conn cut g rfl smallSolve largeSolve table
    (firstBudget ()) (forkBudget ()) 40 slots (BridgeGateQueue.overhead G) (parentFactor 40 root) 882000
    (by dsimp only [slots];omega) (by dsimp only [slots];omega) (by dsimp only [slots];omega)
    (by dsimp only [slots];omega) (fun u f p h => (small u f p h).property)
    (fun u f a p h => (large u f a p h).property) (overhead_price c 40 root ceiling (by omega))
    (entry.trans (Nat.mul_le_mul_left _ sq)) richConstant bridgeConstant

/-- No fork work is allocated to the opposite shore's old vertices. Both
restoration operations and the two tag-arm traversals are included by the
gate callbacks themselves. The `grid` existence premise is proof-erased. -/
def solveCut (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : PersistentForkLoop.Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (K Q root : ℕ) (ceiling : score G c≤root) (room : 1+G.nV+G.nE≤20*(score G c+1))
    (richConstant : richFactor (score G c)+2560*40^2≤K)
    (bridgeConstant : 2*(parentFactor 40 root+4*882000+1920*40^2+19*Q)≤K)
    (next : ∀ rank,rank<score G c → ∀ q,BridgeGateQueue.Solver rank q (potential K Q rank q)) :
    {out : Work (Table G c) // out.ops≤K*(score G c)*localPrice (score G c)} :=
  let r := checkedCut hn hm grid c normal nd single one conn cut closed (fun _ => K) (fun _ => Q) root ceiling room richConstant bridgeConstant next
  ⟨r.val,r.property.2⟩

/-- The positive rows used by the recursive solver are already present
in the bridge table. This view performs no extra price or path scan. -/
def solveCutRowsDeferred (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : PersistentForkLoop.Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (firstBudget forkBudget : Unit → ℕ) (root : ℕ) (ceiling : score G c≤root) (room : 1+G.nV+G.nE≤20*(score G c+1))
    (richConstant : richFactor (score G c)+2560*40^2≤(firstBudget ()))
    (bridgeConstant : 2*(parentFactor 40 root+4*882000+1920*40^2+19*(forkBudget ()))≤(firstBudget ()))
    (next : ∀ rank,rank<score G c → ∀ q,BridgeGateQueue.Solver rank q (potential (firstBudget ()) (forkBudget ()) rank q)) :
    {out : Work (UnitCleanup.Rows G c 2) // out.ops≤(firstBudget ())*(score G c)*localPrice (score G c)} :=
  let r := checkedCut hn hm grid c normal nd single one conn cut closed firstBudget forkBudget root ceiling room richConstant bridgeConstant next
  let paths : UnitCleanup.Rows G c 2 := ⟨r.val.value.val,r.val.value.property,fun z h =>
    (by decide : 0<1).trans_le (r.property.1 z h).symm.le⟩
  ⟨⟨paths,r.val.ops⟩,r.property.2⟩

/-- Read the positive bridge rows with numeric operation bounds. -/
def solveCutRows (hn : 3≤n) (hm : 3≤m) (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : PersistentForkLoop.Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (K Q root : ℕ) (ceiling : score G c≤root) (room : 1+G.nV+G.nE≤20*(score G c+1))
    (richConstant : richFactor (score G c)+2560*40^2≤K)
    (bridgeConstant : 2*(parentFactor 40 root+4*882000+1920*40^2+19*Q)≤K)
    (next : ∀ rank,rank<score G c → ∀ q,BridgeGateQueue.Solver rank q (potential K Q rank q)) :
    {out : Work (UnitCleanup.Rows G c 2) // out.ops≤K*(score G c)*localPrice (score G c)} :=
  solveCutRowsDeferred hn hm grid c normal nd single one conn cut closed (fun _ => K) (fun _ => Q) root
    ceiling room richConstant bridgeConstant next

end Multiflow.DoubleClique.Island.MixedTreeCredit
