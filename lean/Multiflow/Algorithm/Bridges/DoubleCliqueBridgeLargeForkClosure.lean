import Multiflow.Existence.Bridges.DoubleCliqueBridgeForkAllocation

/-! The larger sparse shore keeps every failed fork away from its single
new gate. The tag belongs to the actual bilateral schedule. Any putative
success transfers a saturated packet back to the parent's physical fork. -/
namespace Multiflow.DoubleClique.Island.BridgeLargeForkClosure
open ForkValueScan BridgeSew BridgeSparseProbe OptimizedPricing
open BridgeTagForkPrice (tagged pull splitSupply)
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
variable {n m : ℕ} {G : Network n m} {a b c : Fin G.nE→ℕ} {v : Fin G.nV}

theorem rejected (hn : 0<n) (hm : 0<m) (grid : EulerBound n m 2)
    {P Q : Tight n m} (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)
    (parts : ∀ j,a j+b j+(if j=e then 1 else 0)=c j)
    (left : Read G a (gateVertex (G:=G) e g) P)
    (plan : BridgeLargeTag.Plan G a (gateVertex (G:=G) e g) P Q)
    (far : v≠gateVertex (G:=G) e (!g))
    (localCap : ∀ j,(G.edge j).1=v ∨ (G.edge j).2=v → b j=c j)
    (even : InnerEuler (BridgeRepair.child G (gateVertex (G:=G) e (!g)) plan.tag) (tagged b))
    (base tagBase : ℕ) (parent : (base:ℝ)=2*terminalCeiling G c)
    (attains : (tagBase:ℝ)=2*terminalCeiling (BridgeRepair.child G (gateVertex (G:=G) e (!g)) plan.tag) (tagged b))
    (closed : ∀ D : FourFork G c v,queryScan (fun H => BoundedQuery.value (G:=H) hn hm) base D=none)
    (F : FourFork (BridgeRepair.child G (gateVertex (G:=G) e (!g)) plan.tag) (tagged b) v) :
    queryScan (fun H => BoundedQuery.value (G:=H) hn hm) tagBase F=none := by
  let W := fun H : Network n m => BoundedQuery.value (G:=H) hn hm
  apply (choose_none ..).mpr
  intro i hit
  let D := F.permuted (permutation i)
  let A := pull b far D localCap
  let J := queryGraph A
  let rhs := splitSupply A b
  change W (queryGraph D) (queryCapacity D)=tagBase at hit
  have taggedFull := BridgeTagForkWitness.full_of_hit hn hm grid b far D localCap even
    ((congrArg (fun z : ℕ => (z:ℝ)) hit).trans attains)
  obtain ⟨answer⟩ := taggedFull
  have edge : J.Joins (e.castAdd 2) (gateVertex (G:=G) e g) (gateVertex (G:=G) e (!g)) := by
    cases g <;> simp [J,gateVertex,Network.Joins,queryGraph]
  have keep : gateVertex (G:=J) (e.castAdd 2) (!g)=gateVertex (G:=G) e (!g) := by
    simp only [J,gateVertex,queryGraph,Fin.addCases_left]
  have ordinary : CutParity.Ordinary J (gateVertex (G:=J) (e.castAdd 2) (!g)) := by
    rw [keep]
    cases g <;> simp only [gateVertex,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true]
    all_goals first | exact ord.1 | exact ord.2
  let R := BridgeTagForkWitness.forGate hn hm rhs (e.castAdd 2) (!g) plan.tag ordinary (keep.symm ▸ answer)
  have allocation := BridgeForkAllocation.split A e parts localCap
  let bank := plan.transfer left (BridgeForkPackets.transfer A a (gateVertex (G:=G) e g)) (e.castAdd 2) edge
    (fun j => (allocation j).le) (BridgeForkAllocation.ceilings (BridgeForkAllocation.splitOrdinary A e ord) allocation).ge
    (keep ▸ R)
  let solved := BridgePacketTransfer.fullTable bank
  have amount := optimal_value W (fun H => BoundedQuery.exact_value (G:=H) hn hm)
    (pinned_minmax J hn hm) solved.property
  have same : W J (queryCapacity A)=base := by
    exact_mod_cast (calc
      (W J (queryCapacity A):ℝ) = 2*value (GeneratorAssembly.interpret 2 bank.val) := amount
      _ = 2*terminalCeiling G c := congrArg (fun z => (2:ℝ)*z)
        (bank.property.2.trans (BridgeTagForkWitness.ceiling_split A))
      _ = base := parent.symm)
  exact (show W J (queryCapacity A)≠base from (choose_none ..).mp (closed A) 0) same

end Multiflow.DoubleClique.Island.BridgeLargeForkClosure
