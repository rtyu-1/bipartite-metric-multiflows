import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeContinuation

/-! The two recursive bridge calls pay for live-edge and active-terminal
preparation, restoring both sets of edge names, and reading the two arms. -/
namespace Multiflow.DoubleClique.Island.RoundedBridge
open AlgorithmArithmeticSparse OptimizedPricing BridgeRepair BridgeRouting BridgeSew BridgePacketRead
open BridgeMassOrder GeneratorAssembly PersistentForkLoop
open BridgeGateQueue (Seed)
open private shape scope score_eq from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateCall
open private BridgeGateQueue.unitDeferred from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateCall
open private childRun unit smallRun largeRun from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeContinuation
variable {n m : ℕ} {G : Network n m}

section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
local notation "w" => gateVertex (G:=G) cut.edge g
local notation "H" => child G w t
local notation "d" => capacity stock cut.edge cut.side w t

theorem childRun_work (rank queue : ℕ) (rankEq : score H d=rank)
    (start : ∀ (T : LiveCore.View H d),T=(LiveCore.prepare H d).value →
      ∀ (U : ActiveTerminals.View T.graph) (hr : 0<U.red) (hb : 0<U.blue),
      {seed : Seed hr hb U.graph T.capacity // U.graph.nV≤2*rank+6 → seed.vs.length≤queue})
    (solve : Solver rank queue) (limit : ℕ) (paid : ∀ {a b} ha hb (J : Network a b) z normal one seed score room pending,
      (solve ha hb J z normal one seed score room pending).ops≤limit) :
    let out := childRun hn hm stock normal one cut g t rank queue rankEq start (@solve)
    out.ops+BridgeFastStep.childRead out.value.val≤BridgeGateQueue.overhead G+limit := by
  let certified : BridgeGateQueue.Solver rank queue limit := fun {_ _} ha hb J z normal one seed score room pending =>
    ⟨solve ha hb J z normal one seed score room pending, paid ha hb J z normal one seed score room pending⟩
  have same {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b) (z : Fin J.nE→ℕ) normal one seed score room pending :
      (BridgeGateQueue.unitDeferred (fun _ => limit) (@certified) ha hb J z normal one seed score room pending).val=
        unit (@solve) ha hb J z normal one seed score room pending := by
    have eq : z=(fun _ => 1) := funext one
    subst z
    rfl
  have receipt := (BridgeGateQueue.runDeferred hn hm stock normal one cut g t rank queue (fun _ => limit)
    rankEq start (@certified)).property
  dsimp only [BridgeGateQueue.runDeferred, LiveCore.View.recover, ActiveTerminals.View.recover] at receipt
  rw [same] at receipt
  exact receipt

end
section
variable (hn : 3≤n) (hm : 3≤m) (stock : Fin G.nE→ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock={SaturatedCenter.pin G})
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool)
local notation "bank" => bankCapacity stock cut.edge cut.side
local notation "gate" => gateVertex (G:=G) cut.edge
local notation "tagGraph" => fun k t => child G (gate k) t
local notation "supply" => fun k t => capacity stock cut.edge cut.side (gate k) t

theorem smallRun_work (rank : ℕ) (rankEq : ∀t,score (tagGraph g t) (supply g t)=rank)
    (solve : Solver rank (2*rank+6)) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank g),f.val (gate g)=natural t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank g)+2) (limit : ℕ)
    (paid : ∀ {a b} ha hb (J : Network a b) z normal one seed score room pending,
      (solve ha hb J z normal one seed score room pending).ops≤limit) :
    let out := smallRun hn hm stock normal nd single one cut g rank rankEq (@solve) t free price billEq
    out.ops+BridgeFastStep.childRead out.value.val≤BridgeGateQueue.overhead G+limit :=
  childRun_work hn hm stock normal one cut g t rank (2*rank+6) (rankEq t) _ (@solve) limit (@paid)

theorem largeRun_work (grid : EulerBound n m 2) (rank : ℕ) (rankEq : ∀t,score (tagGraph (!g) t) (supply (!g) t)=rank)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G stock [])
    (solve : Solver rank 1) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G (bank (!g)),f.val (gate (!g))=natural t)
    (permit : BridgeRichPermit.Permit stock (bank g) (bank (!g)) cut.edge g t)
    (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G (bank (!g))+2) (limit : ℕ)
    (paid : ∀ {a b} ha hb (J : Network a b) z normal one seed score room pending,
      (solve ha hb J z normal one seed score room pending).ops≤limit) :
    let out := largeRun hn hm stock normal nd single one cut g grid rank rankEq closed (@solve) t free permit price billEq
    out.ops+BridgeFastStep.childRead out.value.val≤BridgeGateQueue.overhead G+limit :=
  childRun_work hn hm stock normal one cut (!g) t rank 1 (rankEq t) _ (@solve) limit (@paid)

end
end Multiflow.DoubleClique.Island.RoundedBridge
