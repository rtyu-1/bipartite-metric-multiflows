import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedRoadWork
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankWork

/-! Count both rounded square solves on a canonical bank and the single
rounded square solve on a rich shore. Bounding ordinary degrees before
normalization keeps their physical slot counts linear. -/
namespace Karzanov.DoubleClique.Island.RoundedLeafWork

open OptimizedPricing
open private RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private RoundedCanonicalLeaf.baseReport RoundedCanonicalLeaf.base_exact
  RoundedCanonicalLeaf.unitAt RoundedCanonicalLeaf.onEq RoundedCanonicalLeaf.indexedSquare
  from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private RoundedMidpointLeaf.scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
variable {r : ℕ}

def rate (s : ℕ) := 100000000128*2048*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^6

theorem square_le_rate (s : ℕ) : 256*s^2 ≤ rate s := by
  unfold rate
  exact ((Nat.mul_le_mul_right (s^2) (by decide : 256 ≤ 100000000128*2048)).trans
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private theorem allowance {u s : ℕ} (Q : Network 2 r)
    (room : 1+Q.nV+Q.nE ≤ u) (fit : u≤s) :
    RoundedPositiveCalls.allowance 2 r u ≤ rate s :=
  (RoundedPositiveCalls.allowance_mono fit).trans
    (RoundedPositiveCalls.allowance_physical Q s (room.trans fit))

private theorem roads (Q : Network 2 r) (s : ℕ) (fit : 1+3*Q.nV+Q.nE≤s) :
    RoundedRoadWork.roadBudget Q ≤ (1+3*s)*rate s := by
  have first := Nat.mul_le_mul (show Q.nV≤s by omega)
    (Nat.mul_le_mul_left 3 (allowance Q (show 1+Q.nV+Q.nE≤1+3*Q.nV+Q.nE by omega) fit))
  have last := (Nat.mul_le_mul_left 256
    (Nat.pow_le_pow_left (show Q.nV+Q.nE+1≤s by omega) 2)).trans (square_le_rate s)
  exact (Nat.add_le_add first last).trans_eq (by ring)

theorem indexed_work [NeZero r] (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1))
    (eight : Frozen.LocalReports.DegreeEight Q (fun _ => 1)) (s : ℕ)
    (fit : 1+9*Q.nV+264*Q.nE≤s) :
    (RoundedCanonicalLeaf.indexedSquare Q eu).ops ≤ (3+3*s)*rate s := by
  let one := fun _ : Fin Q.nE => 1
  let base := RoundedCanonicalLeaf.baseReport Q
  let hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have init : base.ops ≤ rate s := by
    dsimp only [base, RoundedCanonicalLeaf.baseReport]
    split
    · exact Nat.zero_le _
    · exact (RoundedPositiveCalls.labels_cost (G:=Q) (by decide) hr one
        (fun _ => by dsimp [one]; omega)).trans (allowance Q le_rfl (by omega))
  have same {P : Network 2 r} (eq : P=Q) :
      RoundedCanonicalLeaf.onEq P Q eq eu=RoundedCanonicalLeaf.unitAt Q eu := by cases eq; rfl
  unfold RoundedCanonicalLeaf.indexedSquare
  rw [same]
  change base.ops+(RoundedMidpointLeaf.square Q one _ eu base.value _).ops≤_
  apply (Nat.add_le_add init (RoundedRoadWork.square_cost Q one (fun _ => le_rfl) eu base.value
    (RoundedCanonicalLeaf.base_exact Q).symm)).trans
  split
  · have h := roads Q s (by omega)
    nlinarith only [h, Nat.zero_le (rate s)]
  · let H := BoundedReduction.child one eu
    have mass : ∑ e, one e ≤ Q.nE := by simp [one]
    have size := BoundedReduction.child_size_of_ordinary_degree (G:=Q) one eu 8 eight
    change H.nV+H.nE ≤ 3*Q.nV+(10*8+8)*∑ e, one e at size
    have within : 1+3*H.nV+H.nE≤s := by omega
    have initH := allowance H (u:=1+H.nV+H.nE) le_rfl (by omega : 1+H.nV+H.nE≤s)
    have tail := roads H s within
    change rate s+(RoundedPositiveCalls.allowance 2 r (1+H.nV+H.nE)+RoundedRoadWork.roadBudget H)≤_
    nlinarith only [initH,tail]

end Karzanov.DoubleClique.Island.RoundedLeafWork

namespace Karzanov.DoubleClique.Island.RoundedCanonicalLeaf

open GeneratorAssembly OptimizedPricing CornerReadWork Frozen.LocalReports
open private bank candidate indexedSquare from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private tableCharge from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankSolve
open private RoundedRichBridge.indexed_units from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
variable {n m r : ℕ} {G : Network n m}

private theorem count (Q : Network 2 r) [NeZero r] (eu : InnerEuler Q (fun _ => 1)) :
    (indexedSquare Q eu).value.val.length≤Q.nE := by
  let rows := (indexedSquare Q eu).value.val
  have pos (z) (h : z∈rows) : 0<z.2 := by rw [RoundedRichBridge.indexed_units Q eu z h];decide
  have fit := (indexedSquare Q eu).value.property.1
  have mass : visits (CornerCopyRead.copies rows)≤1*Q.nE := by
    rw [visits_eq_load (by decide : 0<1)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge_cap (by decide : 0<1) rows (fun _ => le_rfl) fit e)
  simpa using (rows_le rows pos).trans ((copies_length _).trans mass)

private def stage (s : ℕ) := (3+3*s)*RoundedLeafWork.rate s+s*(72*s^2+2)+32*s^2

private theorem bank_work (hr : 0<r) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (rt : r≤n+m)
    (d : Fin G.nE→ℕ) (two : ∀e,d e≤2) (eu : InnerEuler G d) (eight : DegreeEight G d)
    (s : ℕ) (room : CanonicalBankSolve.slots G≤s) :
    (bank hr d eu tag metric).ops≤stage s ∧ (bank hr d eu tag metric).value.rows.length≤s := by
  letI : NeZero r := ⟨hr.ne'⟩
  let P := Pooling.network G tag
  let Q := UnitCopyRead.graph P d
  let even := UnitCopyRead.innerEuler P d (Pooling.innerEuler G tag d eu)
  let solved := indexedSquare Q even
  let merged := UnitCopyRead.mergeCopies P d solved.value.val
  let back := Pooling.readCountsWithWork G tag 1 merged
  have es : Q.nE≤G.nE*2 := UnitCopyRead.edge_count_le P d two
  have vs : Q.nV=G.nV+2+r := by change P.nV=_;simp [P,Pooling.network,Terminal,Nat.add_assoc]
  have deg : DegreeEight Q (fun _ => 1) := fun v ord =>
    (UnitCopyRead.degree_eq P d v).trans_le (Pooling.ordinary_degrees G tag d (·≤8) (by decide) eight v ord)
  unfold CanonicalBankSolve.slots at room
  have sq := RoundedLeafWork.indexed_work Q even deg s (by rw [vs];omega)
  change solved.ops≤(3+3*s)*RoundedLeafWork.rate s at sq
  have len : merged.length≤Q.nE := by
    simpa only [merged,UnitCopyRead.mergeCopies_eq,List.length_map] using count Q even
  have step := (Pooling.readCountsWithWork_ops G tag 1 merged).trans (Nat.mul_le_mul_right _ len)
  have restore : back.ops≤s*(72*s^2+2) :=
    step.trans (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 2))
  have table : tableCharge G Q.nE≤32*s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨(Nat.add_le_add (Nat.add_le_add sq restore) table),?_⟩
  change back.value.length≤s
  rw [show back=Pooling.readCountsWithWork G tag 1 merged from rfl,Pooling.readCountsWithWork_eq,List.length_map]
  omega

set_option maxHeartbeats 650000 in
private theorem candidateCost (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (normal : UnitFour G c)
    (s : ℕ) (room : CanonicalBankSolve.slots G≤s) : (candidate hn hm c d fit eu).ops≤2*stage s+12*s+1 := by
  have edge (b : Bool) (e : Fin G.nE) : d b e≤2 := by
    have unit := normal.1 e
    have both := fit e
    cases b <;> omega
  have degrees (b : Bool) : DegreeEight G (d b) := by
    intro v ord
    have cap := IsolatingCuts.degree_budget c d fit v
    rw [normal.2 v ord] at cap
    cases b <;> omega
  let R := bank hn (d false) (eu false) redTag red_metric
  let B := bank hm (d true) (eu true) blueTag blue_metric
  have red := bank_work hn redTag red_metric (by omega) _ (edge false) (eu false) (degrees false) s room
  have blue := bank_work hm blueTag blue_metric (by omega) _ (edge true) (eu true) (degrees true) s room
  change R.ops≤stage s ∧ R.value.rows.length≤s at red
  change B.ops≤stage s ∧ B.value.rows.length≤s at blue
  change R.ops+B.ops+6*(R.value.rows++B.value.rows).length+1≤_
  rw [List.length_append]
  omega

private theorem candidateRate (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (normal : UnitFour G c)
    (s : ℕ) (room : CanonicalBankSolve.slots G≤s) : (candidate hn hm c d fit eu).ops≤256*s*RoundedLeafWork.rate s := by
  apply (candidateCost hn hm c d fit eu normal s room).trans
  have pos : 0<s := by unfold CanonicalBankSolve.slots at room;omega
  have square : s^2 ≤ RoundedLeafWork.rate s :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans (RoundedLeafWork.square_le_rate s)
  let rate := RoundedLeafWork.rate s
  have s2 : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s pos
  have budget : s≤rate := s2.trans square
  have big : rate≤s*rate := Nat.le_mul_of_pos_left _ pos
  have high := Nat.mul_le_mul_left s square
  change s*s^2≤s*rate at high
  change 2*((3+3*s)*rate+s*(72*s^2+2)+32*s^2)+12*s+1≤256*s*rate
  nlinarith


/-- Includes preparing the cut table, both rounded banks, checking the
cached objective and extracting the returned path stock. -/
theorem closedCanonical_work {c : Fin G.nE → ℕ} (hn : 2≤n) (hm : 2≤m)
    (classify : AlgorithmCorrect.Classified n m) (base : ℕ) (data : LiveCore.FrozenInput G c base)
    (nd reach empty mid miss) (s : ℕ) (room : CanonicalBankSolve.slots G ≤ s) :
    (closedCanonical hn hm classify base data nd reach empty mid miss).ops ≤
      320*s*RoundedLeafWork.rate s := by
  let input := CanonicalCuts.ColorTable.prepare G
  have square : s^2 ≤ RoundedLeafWork.rate s :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans (RoundedLeafWork.square_le_rate s)
  have width : G.nV+n+m+G.nE+1≤s := by unfold CanonicalBankSolve.slots at room;omega
  have pos : 0<s := by omega
  have one : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s pos
  have setup : input.ops≤50*s^2 := by
    apply (CanonicalCuts.ColorTable.prepare_bound G).trans
    have v : G.nV≤s := by omega
    have e : G.nE≤s := by omega
    have t : n+m≤s := by omega
    have slots := Nat.mul_le_mul v e
    have terminals := Nat.mul_le_mul v t
    nlinarith
  have full := square.trans (Nat.le_mul_of_pos_left _ pos)
  unfold closedCanonical
  dsimp only
  apply (Nat.add_le_add_right (Nat.add_le_add setup
    (candidateRate (by omega) (by omega) c _ _ _ data.normal s room)) 2).trans
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end Karzanov.DoubleClique.Island.RoundedCanonicalLeaf

namespace Karzanov.DoubleClique.Island.RoundedRichBridge

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing BridgePacketRead
open private localSquare twoPole twoPole_units pooled from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
open private resized dims UnitGraph localEuler edges from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private rows_le from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
open BridgeRichCompact (squareScope)
variable {n m r : ℕ} {G : Network n m}

private theorem local_work {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (eight : ∀ v,CutParity.Ordinary H v → degree H (fun _ => 1) v≤8)
    (S : ℕ) (room : 1+9*H.nV+264*H.nE≤S) :
    (localSquare eq pos H eu).ops≤(3+3*S)*RoundedLeafWork.rate S := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact RoundedLeafWork.indexed_work H eu eight S room

private theorem twoPole_work (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ)
    (four : ∀v,CutParity.Ordinary Q v → degree Q c v≤4) :
    let b := ∑ e,c e
    let S := squareScope b
    (twoPole hr Q c).ops ≤ 24*(4*b+4)^2+8*(2+r)*(4*b+4)+
      (3+3*S)*RoundedLeafWork.rate S+8*(Q.nE+2*b+1)+8*(2*b+1)^2 := by
  let T := (resized Q c).value
  let U := UnitGraph Q c
  let b := ∑e,c e
  have units : U.nE=2*b := edges Q c
  have vs : T.graph.nV≤2*U.nE+2+1 := ActiveTerminals.size_bound U 2 1
  have es : T.graph.nE=U.nE := rfl
  have start := ActiveTerminals.prepare_ops U 2 1
  have eight (v : Fin T.graph.nV) (ordinary : CutParity.Ordinary T.graph v) : degree T.graph (fun _ => 1) v≤8 := by
    have old := (T.ordinary v).mp ordinary
    have physical : CutParity.Ordinary Q (T.vertex v) := old
    have d := UnitCopyRead.degree_eq Q (doubleCapacity (G:=Q) c) (T.vertex v)
    exact (T.degree_eq (fun _ => 1) v).trans_le (d.trans_le ((degree_doubleCapacity c _).trans_le
      (Nat.mul_le_mul_left 2 (four _ physical))))
  have room : 1+9*T.graph.nV+264*T.graph.nE≤squareScope b := by unfold squareScope;omega
  have solved := local_work (dims hr Q c).1 (dims hr Q c).2 T.graph (localEuler Q c) eight _ room
  change (resized Q c).ops+_+_≤_
  change (resized Q c).ops≤_ at start
  rw [units] at start
  change (resized Q c).ops≤24*(2*(2*b)+2+1+1)^2+8*(2+r)*(2*(2*b)+2+1+1) at start
  rw [show 2*(2*b)+2+1+1=4*b+4 by omega] at start
  change (resized Q c).ops+(localSquare _ _ T.graph (localEuler Q c)).ops+(8*(Q.nE+U.nE+1)+8*(U.nE+1)^2)≤_
  rw [units]
  exact (Nat.add_le_add_right (Nat.add_le_add start solved) _).trans_eq (by ring)

private theorem rows (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    (twoPole hr Q c).value.val.length≤2*∑e,c e := by
  let ps := (twoPole hr Q c).value.val
  have positive (z) (hz : z∈ps) : 0<z.2 := by rw [twoPole_units hr Q c z hz]; decide
  have fit : Feasible Q c (interpret 2 ps) := (twoPole hr Q c).value.property.1
  have mass (e : Fin Q.nE) : RawPaths.loadUnits ps e≤2*c e := by
    have h := fit.2 e
    rw [RawPaths.load_interpret,div_le_iff₀ (by norm_num : 0<((2:ℕ):ℝ))] at h
    rw [Nat.mul_comm]
    exact_mod_cast h
  have size := (rows_le ps positive).trans (CornerReadWork.copies_length _)
  rw [CornerReadWork.visits_eq_load (by decide : 0<2)] at size
  exact size.trans ((Finset.sum_le_sum (s:=Finset.univ) (fun e _ => mass e)).trans_eq (Finset.mul_sum ..).symm)

def roundedBudget (G : Network n m) (b : ℕ) :=
  let S := squareScope b
  24*(4*b+4)^2+8*(2+n+m)*(4*b+4)+(3+3*S)*RoundedLeafWork.rate S+
    8*(G.nE+2*b+1)+8*(2*b+1)^2+2*b*(72*(G.nV+1)^2+2)

private theorem pooled_work (hr : 0<r) (tag : Terminal n m→Terminal 2 r) (c : Fin G.nE→ℕ)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) (arity : r≤n+m) :
    let ans := twoPole hr (Pooling.network G tag) c
    ans.ops+(Pooling.readCountsWithWork G tag 1 ans.value.val).ops≤roundedBudget G (∑e,c e) := by
  let Q := Pooling.network G tag
  let b := ∑ e,c e
  let S := squareScope b
  have small : ∀v,CutParity.Ordinary Q v → degree Q c v≤4 :=
    Pooling.ordinary_degrees G tag c (·≤4) (by decide) four
  have square :=  twoPole_work hr Q c small
  have rd := (Pooling.readCountsWithWork_ops G tag 1 (twoPole hr Q c).value.val).trans
    (Nat.mul_le_mul_right _ (rows hr Q c))
  change _≤2*b*(72*(G.nV+1)^2+2) at rd
  have red := Nat.mul_le_mul_right (4*b+4) (Nat.mul_le_mul_left 8 (show 2+r≤2+n+m by omega))
  change (twoPole hr Q c).ops≤24*(4*b+4)^2+8*(2+r)*(4*b+4)+(3+3*S)*RoundedLeafWork.rate S+8*(G.nE+2*b+1)+8*(2*b+1)^2 at square
  change (twoPole hr Q c).ops+_≤_
  unfold roundedBudget
  change _≤24*(4*b+4)^2+8*(2+n+m)*(4*b+4)+(3+3*S)*RoundedLeafWork.rate S+8*(G.nE+2*b+1)+8*(2*b+1)^2+2*b*(72*(G.nV+1)^2+2)
  exact (Nat.add_le_add square rd).trans (by omega)

/-- The square has size at most 28 plus 564 times this shore's live
capacity. Reconstructing its at most twice that many rows is priced in
the original graph. -/
theorem ofIntervals_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s t : Terminal n m) (apart rooted)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) :
    (ofIntervals hn hm c s t apart rooted).ops≤roundedBudget G (∑e,c e) := by
  cases s with
  | inl a =>
    cases t with
    | inl b => exact pooled_work hm (Pooling.ownerTag a) c four (by omega)
    | inr b => simp [dist] at apart
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b => exact pooled_work hn (fun z => Pooling.ownerTag a z.swap) c four (by omega)

end Karzanov.DoubleClique.Island.RoundedRichBridge
