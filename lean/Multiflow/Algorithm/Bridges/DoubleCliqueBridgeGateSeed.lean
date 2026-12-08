import Multiflow.Algorithm.UnitReduction.DoubleCliqueActiveForkQueue
import Multiflow.Existence.Bridges.DoubleCliqueBridgePermittedCut

/-! Baseline and pending queries supplied to each ranked compact shore. A
nontight tag adds two to the cached doubled center bill. A permitted large
shore restarts at a single endpoint, including after terminal restriction. -/
namespace Multiflow.DoubleClique.Island.BridgeGateQueue
open BridgeRichPermit BridgeRepair BridgeTagForkPrice BridgeRouting BridgeSew BridgeSparseProbe
open OptimizedPricing PersistentForkLoop ForkValueScan EdgePriceQuery
open private center_eq from Multiflow.Existence.Bridges.DoubleCliqueBridgeConstantPair
open private shore_noDirect from Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum
variable {n m : Nat} {G : Network n m}

structure Seed (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE→ℕ) where
  vs : List (Fin H.nV)
  base : ℕ
  cache : Cached (PureTagResume.prices hn hm) H d vs
  cost : ∀ J,Optimal H d J → (base:ℝ)=2*value J

section
variable (hn : 0<n) (hm : 0<m) (stock : Fin G.nE→ℕ) (even : InnerEuler G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock={SaturatedCenter.pin G})
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
local notation "B" => bankCapacity stock cut.edge cut.side g
local notation "w" => gateVertex (G:=G) cut.edge g
local notation "H" => child G w t
local notation "d" => capacity stock cut.edge cut.side w t

include even nd single one hn hm in
theorem tagged_cost (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G B+2)
    (free : ¬∃ f∈minimizers G B,f.val w=natural t) :
    ∀ J,Optimal H d J → (price:ℝ)=2*value J := by
  have bank := bankCapacity_eq stock cut.edge cut.side g
  have ordinary : CutParity.Ordinary G w := by cases g <;> first | exact cut.ordinary.2 | exact cut.ordinary.1
  have center := shore_center stock nd even single cut.edge (one _) cut.ordinary cut.side cut.separates cut.closed (cut.side w)
  have childFree : ¬∃ f∈minimizers G (shoreCapacity G stock cut.edge cut.side (cut.side w)),f.val w=natural t := bank ▸ free
  have oldEven := (child_certificate hn hm stock nd even single cut.edge (one _) cut.ordinary cut.side cut.separates
    cut.closed g t childFree).1
  have bankCost : (BridgeConstantPair.centerBill G B:ℝ)=2*terminalCeiling G (shoreCapacity G stock cut.edge cut.side (cut.side w)) := by
    rw [BridgeConstantPair.centerBill,center_eq,bill_cast,bank]
    rw [NoSleeves.center_cost _ (shore_noDirect stock nd cut.edge cut.side _) _ (fun _ => SaturatedCenter.pin_ordinary)]
  intro J opt
  have optimum := tagged_value stock nd cut.edge cut.side w ordinary t oldEven center childFree (pinned_minmax H hn hm) J opt
  rw [billEq]
  push_cast
  rw [bankCost,optimum]
  ring

include even nd single one hn hm in
theorem seed_cost (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G B+2)
    (free : ¬∃ f∈minimizers G B,f.val w=natural t) (T : LiveCore.View H d) (U : ActiveTerminals.View T.graph) :
    ∀ J,Optimal U.graph T.capacity J → (price:ℝ)=2*value J := by
  intro J opt
  have original := T.optimal hn hm ((U.optimal T.capacity J).mpr opt)
  have cost := tagged_cost hn hm stock even nd single one cut g t price billEq free _ original
  simpa only [T.value_eq,U.score] using cost

def small (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G B+2)
    (free : ¬∃ f∈minimizers G B,f.val w=natural t) (T : LiveCore.View H d) (U : ActiveTerminals.View T.graph)
    (hr : 0<U.red) (hb : 0<U.blue) : Seed hr hb U.graph T.capacity :=
  ⟨List.finRange U.graph.nV,price,fun v absent => (absent (List.mem_finRange v)).elim,
    seed_cost hn hm stock even nd single one cut g t price billEq free T U⟩

end

section
variable (hn : 0<n) (hm : 0<m) (stock : Fin G.nE→ℕ) (even : InnerEuler G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock={SaturatedCenter.pin G})
    (one : ∀j,stock j=1) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
local notation "L" => bankCapacity stock cut.edge cut.side g
local notation "R" => bankCapacity stock cut.edge cut.side (!g)
local notation "w" => gateVertex (G:=G) cut.edge (!g)
local notation "H" => child G w t
local notation "d" => capacity stock cut.edge cut.side w t

/-- The caller passes its own prepared views, so recovering the gate does
not repeat either compaction. The only runtime inputs are the compact graph
and the already-computed doubled shore bill. -/
def large (grid : EulerBound n m 2) (price : ℕ) (billEq : price=BridgeConstantPair.centerBill G R+2)
    (free : ¬∃ f∈minimizers G R,f.val w=natural t) (permit : Permit stock L R cut.edge g t)
    (closed : Cached (PureTagResume.prices hn hm) G stock [])
    (T : LiveCore.View H d) (prepared : T=(LiveCore.prepare H d).value)
    (U : ActiveTerminals.View T.graph) (hr : 0<U.red) (hb : 0<U.blue) :
    Seed hr hb U.graph T.capacity := by
  have live := hasEdge w t R T
  refine ⟨pending U.graph live,price,?_,seed_cost hn hm stock even nd single one cut (!g) t price billEq free T U⟩
  apply U.gate_cached hn hm hr hb live
  subst T
  apply compact_cached hn hm w t R _ rfl
  intro x far F
  exact onCut hn hm stock even nd single one cut g grid t free permit far (closed x (by simp)) F

end
end Multiflow.DoubleClique.Island.BridgeGateQueue
