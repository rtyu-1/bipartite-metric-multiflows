import Multiflow.Complexity.Recursion.DoubleCliqueWarmBridgeDebit
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeStep
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichDebit

/-! Charge the four outcomes of the measured rounded bridge to the physical
shore scores. Repeated small callbacks and a single large callback retain
their own path-read costs. The rich solve and gate prices use rounded work. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open AlgorithmArithmeticSparse BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeRouting BridgePacketRead
open private bank_four other_side smallLimit largeLimit small_limit limits from Multiflow.Complexity.Recursion.DoubleCliqueWarmBridgeDebit
variable {n m : ℕ} {G : Network n m}

def roundedBridgeOverhead (G : Network n m) :=
  (G.nV*(n+m)+48*G.nE+4)+(BridgeFastStep.assemblyPrice G+6*(RoundedLeafWork.rate (1+G.nV+G.nE)+1))

private theorem gate_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (one : ∀j,c j=1)
    (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m) :
    (RoundedBridge.gatePrice hn hm c cut g t (bankCapacity c cut.edge cut.side g) rfl).ops+1 ≤
      RoundedLeafWork.rate (1+G.nV+G.nE)+1 := by
  let H := GateQuery.contract G (gateVertex cut.edge g) t
  let b := bankCapacity c cut.edge cut.side g
  have bounded (e : Fin H.nE) : b e ≤ 4*H.nE+1 := by
    change bankCapacity c cut.edge cut.side g e ≤ 4*G.nE+1
    unfold bankCapacity
    split <;> simp [one]
  have q := RoundedPositiveCalls.labels_cost (G:=H) hn hm b bounded
  change (OptimizedPricing.RoundedScalar.report (G:=H) hn hm b).ops≤_ at q
  apply Nat.add_le_add_right
  exact q.trans (RoundedPositiveCalls.allowance_physical H (1+G.nV+G.nE) le_rfl)

set_option maxHeartbeats 800000 in
/-- Both recursive premises are about the observed output table and
its two arm reads. The rounded rich work is paid on its own shore, and a small queue has at most twice its score plus six slots. -/
theorem rounded_measured_price (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (even : InnerEuler G c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (g : Bool) (ordered : g=first (scores c cut.edge cut.side).value)
    (small : BridgeWarmStep.Small c cut g) (large : BridgeWarmStep.Large c cut g)
    (grid : ∀h t,Nonempty (BridgeWarmStep.Child c cut h t))
    (K Q C slots init A H : ℕ) (vertices : G.nV+1≤slots) (terminals : n+m+2≤slots)
    (edges : G.nE+1≤slots) (width : slots≤C*(score G c+1))
    (smallPaid : ∀t f price eq,let out := small t f price eq
      out.ops+BridgeFastStep.childRead out.value.val≤ init+potential K Q (shoreScore c cut g) (2*shoreScore c cut g+6))
    (largePaid : ∀t f p price eq,let out := large t f p price eq
      out.ops+BridgeFastStep.childRead out.value.val≤ init+potential K Q (shoreScore c cut (!g)) 1)
    (parent : roundedBridgeOverhead G≤A*localPrice (score G c)) (entry : init≤H*localPrice (score G c))
    (richConstant : roundedRichFactor (score G c)+2560*C^2≤K) (bridgeConstant : 2*(A+4*H+1920*C^2+19*Q)≤K) :
    (scores c cut.edge cut.side).ops+(RoundedBridge.measured hn hm c nd even single one conn cut g small large).val.ops
      ≤K*(score G c)*localPrice (score G c) := by
  let b := score G c
  let s := shoreScore c cut g
  let t := shoreScore c cut (!g)
  have sorted : s≤t ∧ s+t+1=b := by
    simpa only [s,t,b,ordered] using physical_split (by omega : 0<n) c nd cut (one _)
  have r := rounded_rich_pair (by omega : 0<n) c nd cut one slots C vertices terminals edges width
  rw [←ordered] at r
  have banked := bank_score (by omega : 0<n) c cut g
  have positive : 0<s := Nat.zero_lt_of_lt (Nat.lt_of_succ_le banked)
  have numeric := limits (K:=K) (Q:=Q) (b:=b) (s:=s) (t:=t) (price:=roundedBridgeOverhead G) (init:=init)
    positive sorted.1 sorted.2.le parent entry richConstant bridgeConstant r.1 r.2
  let lo := smallLimit K Q C s b init
  let hi := largeLimit K Q t init
  let lim (h : Bool) := if h=g then lo else hi
  have left : lim g=lo := if_pos rfl
  have right : lim (!g)=hi := if_neg (by cases g <;> decide)
  have richB (h : Bool) : RoundedRichBridge.roundedBudget G (bank c cut h)≤lim h := by
    by_cases hit : h=g
    · rw [hit,left];exact numeric.1
    · rw [other_side hit,right];exact numeric.2.1
  let report := RoundedBridge.measured hn hm c nd even single one conn cut g small large
  have paid := RoundedBridge.measured_paid hn hm c nd even single one conn cut g small large grid
    (RoundedLeafWork.rate (1+G.nV+G.nE)+1) (gate_fee _ _ c one cut) lim
    (fun u f p h => (smallPaid u f p h).trans ((small_limit K Q C s b init).trans_eq left.symm))
    (fun u f x p h => (largePaid u f x p h).trans_eq ((Nat.add_comm _ _).trans right.symm))
    (fun h u v apart rooted =>
      (RoundedRichBridge.ofIntervals_work _ _ _ u v apart rooted (bank_four c normal cut h)).trans (richB h))
  rw [left,right] at paid
  have measured := Nat.add_le_add (scores_ops c cut.edge cut.side) paid
  have actual : (scores c cut.edge cut.side).ops+report.val.ops≤roundedBridgeOverhead G+3*lo+hi :=
    measured.trans_eq (by unfold roundedBridgeOverhead; ac_rfl)
  exact actual.trans numeric.2.2

end Multiflow.DoubleClique.Island.MixedTreeCredit
