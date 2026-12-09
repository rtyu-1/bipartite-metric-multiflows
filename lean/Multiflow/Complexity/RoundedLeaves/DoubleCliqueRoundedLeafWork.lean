import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedRoadWork
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge

/-! Work of the indexed two-pole solve on a rich bridge shore. Bounding ordinary
vertex degrees before normalization keeps the physical input size linear. -/
namespace Multiflow.DoubleClique.Island.RoundedLeafWork

open OptimizedPricing
open private RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private RoundedIndexedSquare.baseReport RoundedIndexedSquare.base_exact
  RoundedIndexedSquare.unitAt RoundedIndexedSquare.onEq RoundedIndexedSquare.indexedSquare
  from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedIndexedSquare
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
    (RoundedIndexedSquare.indexedSquare Q eu).ops ≤ (3+3*s)*rate s := by
  let one := fun _ : Fin Q.nE => 1
  let base := RoundedIndexedSquare.baseReport Q
  let hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have init : base.ops ≤ rate s := by
    dsimp only [base, RoundedIndexedSquare.baseReport]
    split
    · exact Nat.zero_le _
    · exact (RoundedPositiveCalls.labels_cost (G:=Q) (by decide) hr one
        (fun _ => by dsimp [one]; omega)).trans (allowance Q le_rfl (by omega))
  have same {P : Network 2 r} (eq : P=Q) :
      RoundedIndexedSquare.onEq P Q eq eu=RoundedIndexedSquare.unitAt Q eu := by cases eq; rfl
  unfold RoundedIndexedSquare.indexedSquare
  rw [same]
  change base.ops+(RoundedMidpointLeaf.square Q one _ eu base.value _).ops≤_
  apply (Nat.add_le_add init (RoundedRoadWork.square_cost Q one (fun _ => le_rfl) eu base.value
    (RoundedIndexedSquare.base_exact Q).symm)).trans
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

end Multiflow.DoubleClique.Island.RoundedLeafWork

namespace Multiflow.DoubleClique.Island.RoundedRichBridge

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

end Multiflow.DoubleClique.Island.RoundedRichBridge
