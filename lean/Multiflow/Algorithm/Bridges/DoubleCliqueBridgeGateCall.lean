import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateSeed
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRankedChild
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArmReadWork
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup

/-! Both bridge continuations use the same live-edge and three-per-color
terminal preparation. The recursive call receives its physical score and
certified queue. Return both changes of path names and pay for the physical
tag reader that the bilateral schedule calls afterwards. -/
namespace Multiflow.DoubleClique.Island.BridgeGateQueue
open AlgorithmArithmeticSparse OptimizedPricing BridgeRepair BridgeRouting BridgeSew BridgePacketRead
open BridgeMassOrder GeneratorAssembly PersistentForkLoop
open private sizes row_volume from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- Bounds the two index constructions, positive path restoration, and the
two tagged-arm reads in terms of the parent's physical graph. -/
def overhead (G : Network n m) := 2000*(2+G.nV+G.nE)^2

theorem overhead_scope (rank : ℕ) (room : 1+G.nV+G.nE≤20*(rank+1)) :
    overhead G≤882000*(rank+1)^2 := by
  have slots : 2+G.nV+G.nE≤21*(rank+1) := by omega
  exact (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left slots 2)).trans_eq (by ring)

abbrev Solver (rank queue budget : ℕ) :=
  ∀ {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b) (z : Fin J.nE→ℕ),
    UnitFour J z → (∀j,z j=1) → (seed : Seed (by omega : 0<a) (by omega : 0<b) J z) →
    score J z=rank → 1+J.nV+11*J.nE≤20*(rank+1) → seed.vs.length≤queue →
    { out : Work (UnitCleanup.Rows J z 2) // out.ops≤budget }

/-- On the live view each retained capacity is one. Pass that constant
function to the recursive solver so it never consults a physical shore
membership predicate during later price evaluations. The deferred upper
bound is used only in proofs. -/
private def unitDeferred {rank queue : ℕ} (limit : Unit→ℕ) (solve : Solver rank queue (limit ())) :
    Solver rank queue (limit ()) := by
  intro a b ha hb J z normal one seed rankEq room pending
  have eq : z=(fun _ => 1) := funext one
  subst z
  exact solve ha hb J (fun _ => 1) normal one seed rankEq room pending

private theorem shape (c : Fin G.nE→ℕ) (normal : UnitFour G c) (one : ∀j,c j=1)
    (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
    (T : LiveCore.View (child G (gateVertex cut.edge g) t) (capacity c cut.edge cut.side (gateVertex cut.edge g) t)) :
    UnitFour T.graph T.capacity ∧ ∀j,T.capacity j=1 := by
  let w := gateVertex (G:=G) cut.edge g
  let v := gateVertex (G:=G) cut.edge (!g)
  have join : G.Joins cut.edge v w := by cases g <;> simp [v,w,gateVertex,Network.Joins]
  have across : cut.side v≠cut.side w := by cases g <;> simp [v,w,gateVertex,cut.separates,cut.separates.symm]
  apply T.normal
  · intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [capacity,Fin.addCases_left,one];split <;> decide
    · simp [capacity]
  · intro x ord
    rw [child_degree c cut.edge v w t join (one _) cut.side across cut.closed x ord,normal.2 x ord]
    split <;> simp

private theorem scope (T : ActiveTerminals.View G) (one : ∀j,c j=1)
    (width : T.graph.nV≤2*G.nE+6) {rank : ℕ} (s : score T.graph c=rank) :
    1+T.graph.nV+11*T.graph.nE≤20*(rank+1) ∧ T.graph.nV≤2*rank+6 := by
  have eq : (∑e,c e)=G.nE := by simp [one]
  have mass : G.nE≤rank := by
    change 2*ordinaryMass T.graph c+(∑e,c e)=rank at s
    omega
  change 1+T.graph.nV+11*G.nE≤_ ∧ _
  omega

private theorem score_eq {H : Network n m} {d : Fin (H).nE→ℕ} (T : LiveCore.View H d)
    (U : ActiveTerminals.View T.graph) : score U.graph T.capacity=score H d := by
  have compact := compact_score d T
  unfold score at compact ⊢
  rw [BridgeChildTerminals.ordinary_mass]
  exact compact

section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
local notation "w" => gateVertex (G:=G) cut.edge g
local notation "H" => child G w t
local notation "d" => capacity stock cut.edge cut.side w t

def runDeferred (rank queue : ℕ) (limit : Unit→ℕ) (rankEq : score H d=rank)
    (start : ∀ (T : LiveCore.View H d),T=(LiveCore.prepare H d).value →
      ∀ (U : ActiveTerminals.View T.graph) (hr : 0<U.red) (hb : 0<U.blue),
      {seed : Seed hr hb U.graph T.capacity // U.graph.nV≤2*rank+6 → seed.vs.length≤queue})
    (solve : Solver rank queue (limit ())) :
    {out : Work (Table H d) // out.ops+BridgeFastStep.childRead out.value.val≤overhead G+limit ()} := by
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
  let out := unitDeferred limit solve lo.1 lo.2 U.graph T.capacity norm shape.2 initial.val sz room.1 (initial.property room.2)
  let paths := out.val.value.paths
  let recovered := T.recover (by omega) (by omega) (U.recover T.capacity ⟨paths,out.val.value.optimal⟩)
  let restore := 6*(paths.length+(paths.map fun z => z.1.steps.length).sum)
  let setup := prep.ops+roots.ops+8*(G.nE+1)*(n+m+1)+U.graph.nV+2
  refine ⟨⟨recovered,setup+out.val.ops+restore⟩,?_⟩
  let S := 2+G.nV+G.nE
  have e : G.nE+1≤S := by dsimp [S];omega
  have v : G.nV≤S := by dsimp [S];omega
  have tags := (SparseNewton.QueryBudget.terminal_count G).trans v
  have Tsmall := (sizes T).2
  change T.graph.nE≤G.nE+1 at Tsmall
  have es := Tsmall.trans e
  have us : U.graph.nE≤S := es
  have usV : U.graph.nV≤2*S+6 := width.trans (by omega)
  have physical : 1+(H).nV+(H).nE≤S := by change 1+G.nV+(G.nE+1)≤_;dsimp [S];omega
  have p : prep.ops≤9*(S+1)^2 := LiveCore.prepare_at_size H d physical
  have q : roots.ops≤24*(2*S+7)^2+8*S*(2*S+7) := by
    apply (ActiveTerminals.prepare_ops T.graph 3 3).trans
    have width' : 2*T.graph.nE+3+3+1≤2*S+7 := by omega
    exact Nat.add_le_add (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left width' 2))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 tags) width')
  have volume := row_volume (by decide : 0<2) paths out.val.value.positive norm.1 out.val.value.optimal.1
  have read : restore≤24*S := by dsimp [restore];omega
  have nr : recovered.val.length=paths.length := by
    simp [recovered,LiveCore.View.recover,ActiveTerminals.View.recover,ActiveTerminals.View.counts]
  have childOne : d ((0:Fin 1).natAdd G.nE)=1 := by simp [capacity]
  have paid := BridgeFastStep.childRead_work d recovered childOne
  have unit (j : Fin (H).nE) : d j≤1 := by
    refine Fin.addCases (fun j => ?_) (fun _ => ?_) j
    · simp only [capacity,Fin.addCases_left,one];split <;> decide
    · simp [capacity]
  have total : (∑j,d j)≤S := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => unit j)).trans
    simpa using e
  rw [nr] at paid
  have work : BridgeFastStep.childRead recovered.val≤4*S+(S+2)*(2*S)+(5*S+16)*(2*S+2)+4 := by
    have L := Nat.mul_le_mul (Nat.add_le_add_right v 2) (Nat.mul_le_mul_left 2 total)
    have R := Nat.mul_le_mul (show 4*G.nV+n+m+16≤5*S+16 by omega)
      (show 2*(∑j,d j)+2≤2*S+2 by omega)
    exact paid.trans (by omega)
  have bank : 8*(G.nE+1)*(n+m+1)≤8*S*(S+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 e) (Nat.add_le_add_right tags 1)
  have hS : 2≤S := by dsimp [S];omega
  have billed := out.property
  change setup+out.val.ops+restore+BridgeFastStep.childRead recovered.val≤2000*S^2+limit ()
  dsimp only [setup]
  nlinarith only [p,q,work,bank,read,billed,usV,hS,Nat.mul_le_mul hS hS, Nat.mul_le_mul_right S hS]

def run (rank queue budget : ℕ) (rankEq : score H d=rank)
    (start : ∀ (T : LiveCore.View H d),T=(LiveCore.prepare H d).value →
      ∀ (U : ActiveTerminals.View T.graph) (hr : 0<U.red) (hb : 0<U.blue),
      {seed : Seed hr hb U.graph T.capacity // U.graph.nV≤2*rank+6 → seed.vs.length≤queue})
    (solve : Solver rank queue budget) :
    {out : Work (Table H d) // out.ops+BridgeFastStep.childRead out.value.val≤overhead G+budget} :=
  runDeferred hn hm stock normal one cut g t rank queue (fun _ => budget) rankEq start solve

end
section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock={SaturatedCenter.pin G})
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool)
local notation "bank" => bankCapacity stock cut.edge cut.side
local notation "gate" => gateVertex (G:=G) cut.edge
local notation "tagGraph" => fun k t => child G (gate k) t
local notation "supply" => fun k t => capacity stock cut.edge cut.side (gate k) t

private theorem even_of (normal : UnitFour G stock) : InnerEuler G stock := fun v h => by
  rw [normal.2 v h]; decide

def smallDeferred (rank : ℕ) (limit : Unit→ℕ) (rankEq : ∀t,score (tagGraph g t) (supply g t)=rank)
    (solve : Solver rank (2*rank+6) (limit ())) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank g),f.val (gate g)=natural t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank g)+2) :=
  runDeferred hn hm stock normal one cut g t rank (2*rank+6) limit (rankEq t)
    (fun T _ U hr hb => ⟨small (by omega) (by omega) stock (even_of stock normal) nd single one cut g t
      price billEq free T U hr hb,fun width => by simpa only [small,List.length_finRange] using width⟩) solve

def smallCall (rank budget : ℕ) (rankEq : ∀t,score (tagGraph g t) (supply g t)=rank)
    (solve : Solver rank (2*rank+6) budget) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank g),f.val (gate g)=natural t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank g)+2) :=
  smallDeferred hn hm stock normal nd single one cut g rank (fun _ => budget) rankEq solve t free price billEq


def largeDeferred (grid : EulerBound n m 2) (rank : ℕ) (limit : Unit→ℕ) (rankEq : ∀t,score (tagGraph (!g) t) (supply (!g) t)=rank)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G stock [])
    (solve : Solver rank 1 (limit ())) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank (!g)),f.val (gate (!g))=natural t)
    (permit : BridgeRichPermit.Permit stock (bank g) (bank (!g)) cut.edge g t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank (!g))+2) :=
  runDeferred hn hm stock normal one cut (!g) t rank 1 limit (rankEq t)
    (fun T prep U hr hb => ⟨large (by omega) (by omega) stock (even_of stock normal) nd single one cut g t grid
      price billEq free permit closed T prep U hr hb,fun _ => le_rfl⟩) solve

def largeCall (grid : EulerBound n m 2) (rank budget : ℕ) (rankEq : ∀t,score (tagGraph (!g) t) (supply (!g) t)=rank)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G stock [])
    (solve : Solver rank 1 budget) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank (!g)),f.val (gate (!g))=natural t)
    (permit : BridgeRichPermit.Permit stock (bank g) (bank (!g)) cut.edge g t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank (!g))+2) :=
  largeDeferred hn hm stock normal nd single one cut g grid rank (fun _ => budget) rankEq closed solve t free permit price billEq


end

open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

theorem frozen_cached (hn : 0<n) (hm : 0<m) {base : ℕ} (data : LiveCore.FrozenInput G c base) :
    Cached (PureTagResume.prices hn hm) G c [] := by
  intro x _ F
  have p : PureTagResume.prices hn hm G c=base := base_eq hn hm data.attained
  rw [p]
  exact data.closed hn hm x F

end Multiflow.DoubleClique.Island.BridgeGateQueue
