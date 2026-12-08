import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeWarmStep
import Multiflow.Complexity.Recursion.DoubleCliqueMixedRichDebit

/-! Charge the chosen, gated bridge schedule directly. Its small callbacks
can start with the complete active queue, while its large callback has at
most one pending gate. A rich close is paid internally on either side. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open AlgorithmArithmeticSparse BridgeTreeCredit BridgeMassOrder BridgeRepair BridgeRouting BridgePacketRead
variable {n m : ℕ} {G : Network n m}

private theorem bank_four (c : Fin G.nE→ℕ) (normal : UnitFour G c) (cut : BridgeBatchSearch.Cut G) (g : Bool) :
    ∀v,CutParity.Ordinary G v → degree G (bankCapacity c cut.edge cut.side g) v≤4 := by
  intro v ordinary
  rw [←normal.2 v ordinary]
  have le (j) : bankCapacity c cut.edge cut.side g j≤c j := by unfold bankCapacity;split <;> omega
  apply Finset.sum_le_sum
  intro j _
  dsimp only
  split <;> split <;> first | exact Nat.add_le_add (le _) (le _) | exact Nat.add_le_add (le _) le_rfl |
    exact Nat.add_le_add le_rfl (le _) | exact le_rfl

private theorem other_side {h g : Bool} (neq : h≠g) : h=(!g) := by
  cases h <;> cases g <;> simp_all

private def smallLimit (K Q C s b init : ℕ) := potential K Q s (2*s+6)+(init+(640*C^2)*((s+1)*localPrice b))
private def largeLimit (K Q t init : ℕ) := potential K Q t 1+init

private theorem small_limit (K Q C s b init : ℕ) :
    init+potential K Q s (2*s+6)≤smallLimit K Q C s b init := by unfold smallLimit;omega

private theorem limits {K Q C b s t A H R init price r₁ r₂ : ℕ} (pos : 0<s) (ordered : s≤t) (split : s+t+1≤b)
    (parent : price≤A*localPrice b) (entry : init≤H*localPrice b)
    (rich : R+2560*C^2≤K) (constant : 2*(A+4*H+1920*C^2+19*Q)≤K)
    (small : r₁≤R*budget s+(640*C^2)*((s+1)*localPrice b)) (large : r₂≤(R+2560*C^2)*budget t) :
    r₁≤smallLimit K Q C s b init ∧ r₂≤largeLimit K Q t init ∧
    price+3*smallLimit K Q C s b init+largeLimit K Q t init≤K*b*localPrice b := by
  have left := Nat.mul_le_mul_right (budget s) (show R≤K by omega)
  have right := Nat.mul_le_mul_right (budget t) rich
  constructor
  · unfold smallLimit potential; omega
  constructor
  · unfold largeLimit potential; omega
  let F := A+4*H+1920*C^2+19*Q
  let P := localPrice b
  let extra := 640*C^2*((s+1)*P)
  have factor : F*(s+1)≤K*s := calc
    _ ≤ F*(2*s) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*F)*s := by ring
    _ ≤ K*s := Nat.mul_le_mul_right s constant
  have paid := Nat.mul_le_mul_right P factor
  unfold F at paid
  have fee := Nat.mul_le_mul_right P (Nat.mul_le_mul_left Q (show 3*(2*s+6)+1≤19*(s+1) by omega))
  have par := parent.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right A (Nat.succ_pos s)) le_rfl)
  have gate := entry.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right H (Nat.succ_pos s)) le_rfl)
  change price≤A*(s+1)*P at par
  change init≤H*(s+1)*P at gate
  have debit : (price+K*P)+3*(init+extra)+init+Q*(3*(2*s+6)+1)*P≤K*(s+1)*P := by
    unfold extra;nlinarith only [paid,fee,par,gate]
  have weight := bridge_price (K:=K) (Q:=Q) (q:=0) (r:=1) (f:=1) ordered
    (show s+t<b by omega) (by decide) debit
  change (price+K*P)+3*smallLimit K Q C s b init+largeLimit K Q t init≤potential K Q b 0 at weight
  have eq : potential K Q b 0=K*((b+1)*P) := by unfold potential budget P localPrice;ring
  rw [eq] at weight
  change price+3*smallLimit K Q C s b init+largeLimit K Q t init≤K*b*P
  nlinarith only [weight]

set_option maxHeartbeats 800000 in
/-- Both recursive premises are about the observed output table and
its two arm reads. The constant for the rich solve is discharged by
`rich_pair`, and a small queue has at most twice its score plus six slots. -/
theorem measured_price (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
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
    (parent : overhead G≤A*localPrice (score G c)) (entry : init≤H*localPrice (score G c))
    (richConstant : richFactor (score G c)+2560*C^2≤K) (bridgeConstant : 2*(A+4*H+1920*C^2+19*Q)≤K) :
    (scores c cut.edge cut.side).ops+(BridgeWarmStep.measured hn hm c nd even single one conn cut g small large grid).work.ops
      ≤K*(score G c)*localPrice (score G c) := by
  let b := score G c
  let s := shoreScore c cut g
  let t := shoreScore c cut (!g)
  have sorted : s≤t ∧ s+t+1=b := by
    simpa only [s,t,b,ordered] using physical_split (by omega : 0<n) c nd cut (one _)
  have r := rich_pair (by omega : 0<n) c nd cut one slots C vertices terminals edges width
  rw [←ordered] at r
  have banked := bank_score (by omega : 0<n) c cut g
  have positive : 0<s := Nat.zero_lt_of_lt (Nat.lt_of_succ_le banked)
  have numeric := limits (K:=K) (Q:=Q) (b:=b) (s:=s) (t:=t) (price:=overhead G) (init:=init)
    positive sorted.1 sorted.2.le parent entry richConstant bridgeConstant r.1 r.2
  let lo := smallLimit K Q C s b init
  let hi := largeLimit K Q t init
  let lim (h : Bool) := if h=g then lo else hi
  have left : lim g=lo := if_pos rfl
  have right : lim (!g)=hi := if_neg (by cases g <;> decide)
  have richB (h : Bool) : BridgeRichCompact.budget G (bank c cut h)≤lim h := by
    by_cases hit : h=g
    · rw [hit,left];exact numeric.1
    · rw [other_side hit,right];exact numeric.2.1
  let report := BridgeWarmStep.measured hn hm c nd even single one conn cut g small large grid
  have paid := report.paid lim (fun u f p h => (smallPaid u f p h).trans ((small_limit K Q C s b init).trans_eq left.symm)) (fun u f x p h => (largePaid u f x p h).trans_eq
      ((Nat.add_comm _ _).trans right.symm)) (fun h u v apart rooted =>
      (BridgeRichCompact.ofIntervals_work _ _ _ u v apart rooted (bank_four c normal cut h)).trans (richB h))
  rw [left,right] at paid
  have measured := Nat.add_le_add (scores_ops c cut.edge cut.side) paid
  have actual : (scores c cut.edge cut.side).ops+report.work.ops≤overhead G+3*lo+hi := measured.trans_eq (by unfold overhead;ac_rfl)
  exact actual.trans numeric.2.2

end Multiflow.DoubleClique.Island.MixedTreeCredit
