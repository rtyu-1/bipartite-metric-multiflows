import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichForkClosure
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichTagSchedule
import Multiflow.Existence.Bridges.DoubleCliqueBridgeLargeTag

/-! Instantiate distant fork transport at the actual physical cut and
cached scalar price. The child's nontight tag fixes its exact saturated
price; the geometry and fork incidence need no further input. -/
namespace Multiflow.DoubleClique.Island.BridgeRichPermit

open AlgorithmArithmeticSparse OptimizedPricing ForkValueScan BridgeRouting BridgeRepair BridgeSew BridgePacketRead
open BridgeSparseProbe
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
open private shore_noDirect from Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum
variable {n m : ℕ} {G : Network n m} {v : Fin G.nV}

theorem plan_permit (c a b : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) {P Q : Tight n m}
    (left : Read G a (gateVertex cut.edge g) P)
    (plan : BridgeLargeTag.Plan G a (gateVertex cut.edge g) P Q) : Permit c a b cut.edge g plan.tag := by
  intro _ D allocation right
  have edge : (queryGraph D).Joins (cut.edge.castAdd 2) (gateVertex (G:=G) cut.edge g)
      (gateVertex (G:=G) cut.edge (!g)) := by cases g <;> simp [gateVertex,queryGraph,Network.Joins]
  exact ⟨plan.transfer left (BridgeForkPackets.transfer D a (gateVertex cut.edge g)) (cut.edge.castAdd 2) edge
    (fun j => (allocation j).le) (BridgeForkAllocation.ceilings (BridgeForkAllocation.splitOrdinary D cut.edge cut.ordinary) allocation).ge right⟩

section
variable (hn : 0<n) (hm : 0<m) (stock : Fin G.nE→ℕ) (even : InnerEuler G stock) (nd : NoSleeves.NoDirect stock)
    (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (cut : BridgeBatchSearch.Cut G) (g : Bool)
local notation "L" => bankCapacity stock cut.edge cut.side g
local notation "R" => bankCapacity stock cut.edge cut.side (!g)
local notation "w" => gateVertex (G:=G) cut.edge (!g)

include even nd single one in
def fullBank (table : Table G L) : BridgePacketTransfer.Full G L := by
  apply full_of_center hn hm L _ _ table
  · rw [bankCapacity_eq]
    exact shore_noDirect stock nd cut.edge cut.side _
  · rw [bankCapacity_eq]
    exact shore_center stock nd even single cut.edge (one _) cut.ordinary cut.side cut.separates cut.closed _

include even nd single one in
theorem onCut (grid : EulerBound n m 2) (t : Terminal n m)
    (free : ¬∃ f∈minimizers G R,f.val w=natural t)
    (permit : Permit stock L R cut.edge g t) (far : v≠w)
    (closed : ∀ D : FourFork G stock v,
      queryScan (fun H => BoundedQuery.value (G:=H) hn hm) (BoundedQuery.value hn hm stock) D=none)
    (F : FourFork (child G w t) (capacity stock cut.edge cut.side w t) v) :
    queryScan (fun H => BoundedQuery.value (G:=H) hn hm)
      (BoundedQuery.value (G:=child G w t) hn hm (capacity stock cut.edge cut.side w t)) F=none := by
  let H := child G w t
  let d := capacity stock cut.edge cut.side w t
  let W := fun V : Network n m => BoundedQuery.value (G:=V) hn hm
  have same := bankCapacity_eq stock cut.edge cut.side (!g)
  have childFree : ¬∃ f∈minimizers G (shoreCapacity G stock cut.edge cut.side (cut.side w)),f.val w=natural t :=
    same ▸ free
  have oldEven := (child_certificate hn hm stock nd even single cut.edge (one _) cut.ordinary cut.side cut.separates
    cut.closed (!g) t childFree).1
  have ordinary : CutParity.Ordinary G w := by cases g <;> first | exact cut.ordinary.2 | exact cut.ordinary.1
  have center := shore_center stock nd even single cut.edge (one _) cut.ordinary cut.side cut.separates cut.closed (cut.side w)
  obtain ⟨A,ha,_⟩ := (BoundedQuery.physical_optimum (G:=G) hn hm stock).1
  obtain ⟨B,hb,_⟩ := (BoundedQuery.physical_optimum (G:=H) hn hm d).1
  have old := optimal_value W (fun T => BoundedQuery.exact_value (G:=T) hn hm) (pinned_minmax G hn hm) ha
  have root := tight_at_minimizer stock (pinned_minmax G hn hm) ha
    (show SaturatedCenter.pin G∈minimizers G stock by rw [single];simp)
  have pin := NoSleeves.center_cost stock nd (SaturatedCenter.pin G) (fun _ => SaturatedCenter.pin_ordinary)
  have current := optimal_value W (fun T => BoundedQuery.exact_value (G:=T) hn hm) (pinned_minmax H hn hm) hb
  have childPrice := tagged_value stock nd cut.edge cut.side w ordinary t oldEven center childFree (pinned_minmax H hn hm) B hb
  have capPrice := one_arm_ceiling stock cut.edge cut.side w ordinary t
  have lc := localCap_of_fork stock cut (!g) t far F
  apply rejected hn hm grid cut.edge g cut.ordinary (parts_of_cut stock nd one cut g) t permit far lc
    oldEven (W G stock) (W H d) _ _ closed F
  · exact old.trans (congrArg (fun z : ℝ => 2*z) (root.trans pin))
  · exact current.trans (congrArg (fun z : ℝ => 2*z) (childPrice.trans capPrice.symm))

end
end Multiflow.DoubleClique.Island.BridgeRichPermit
