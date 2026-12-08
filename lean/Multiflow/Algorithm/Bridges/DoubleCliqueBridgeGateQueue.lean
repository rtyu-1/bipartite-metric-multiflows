import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeLargeForkClosure
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenForkClosure
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildTerminals

/-! Reuse failed physical fork queries on a positively compacted tagged
shore. Its last live physical slot is the appended terminal arm, so an
indexed endpoint lookup returns the entire new pending queue. -/
namespace Multiflow.DoubleClique.Island.BridgeGateQueue
open BridgeRepair BridgeTagForkPrice LiveCore ForkValueScan PersistentForkLoop OptimizedPricing
open private select select_spec slot slot_eq from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCore
variable {n m : Nat} {G : Network n m}

private theorem ordered (H : Network n m) (d : Fin H.nE→Nat) :
    StrictMono (prepare H d).value.edge := by
  let test (j : Fin H.nE) : AlgorithmArithmeticSparse.Work Bool := ⟨decide (0<d j),1⟩
  let es := (select test (List.finRange H.nE)).value
  have eq := (select_spec test (List.finRange H.nE) (B:=1) (fun _ => le_rfl)).1
  have sorted : es.Sorted (·<·) := by
    dsimp only [es]
    rw [eq]
    exact (List.pairwise_lt_finRange _).filter _
  intro i j lt
  change slot es i<slot es j
  simp only [slot_eq]
  exact sorted.rel_get_of_lt lt

/-- Both the live-core representation and any subsequent reindexing of
terminal names use this physical edge index. -/
def lastSlot (H : Network n m) (live : 0<H.nE) : Fin H.nE :=
  ⟨H.nE-1,by omega⟩

private def newArm (G : Network n m) := (0 : Fin 1).natAdd G.nE

private theorem active (b : Fin G.nE→Nat) : 0<tagged b (newArm G) := by simp [tagged,newArm]

theorem hasEdge (w : Fin G.nV) (t : Terminal n m) (b : Fin G.nE→Nat)
    (T : View (child G w t) (tagged b)) : 0<T.graph.nE := by
  obtain ⟨j,_⟩ := T.cover (newArm G) (active b)
  exact Nat.zero_lt_of_lt j.isLt

/-- The compact final edge names exactly the old gate and its tagged root. -/
theorem gate_eq (w : Fin G.nV) (t : Terminal n m) (b : Fin G.nE→Nat) :
    let T := (prepare (child G w t) (tagged b)).value
    T.vertex (T.graph.edge (lastSlot T.graph (hasEdge w t b T))).1=w := by
  let T := (prepare (child G w t) (tagged b)).value
  let last := lastSlot T.graph (hasEdge w t b T)
  obtain ⟨j,hit⟩ := T.cover (newArm G) (active b)
  have le : j≤last := by change j.val≤T.graph.nE-1;have := j.isLt;omega
  have after := (ordered (child G w t) (tagged b)).monotone le
  change T.edge j≤T.edge last at after
  rw [hit] at after
  have same : T.edge last=newArm G := by
    apply Fin.ext
    have bound := (T.edge last).isLt
    change (T.edge last).val<G.nE+1 at bound
    change G.nE+0≤(T.edge last).val at after
    change (T.edge last).val=G.nE+0
    omega
  have ends := congrArg Prod.fst (T.endpoints last)
  change T.vertex (T.graph.edge last).1=((child G w t).edge (T.edge last)).1 at ends
  rw [same] at ends
  change T.vertex (T.graph.edge last).1=w
  simpa [BridgeRepair.child,newArm] using ends

def pending (H : Network n m) (live : 0<H.nE) : List (Fin H.nV) :=
  [(H.edge (lastSlot H live)).1]

@[simp] theorem pending_length (H : Network n m) (live) : (pending H live).length=1 := rfl

/-- All remote tests are inherited without executing any of the pairing
queries. The base is transported by exact live-capacity restriction. -/
theorem compact_cached (hn : 0<n) (hm : 0<m) (w : Fin G.nV) (t : Terminal n m)
    (b : Fin G.nE→Nat) (base : Nat)
    (base_eq : PureTagResume.prices hn hm (child G w t) (tagged b)=base)
    (remote : ∀ x, x≠w → ∀ P : FourFork (child G w t) (tagged b) x,
      queryScan (PureTagResume.prices hn hm) base P=none) :
    let T := (prepare (child G w t) (tagged b)).value
    Cached (PureTagResume.prices hn hm) T.graph T.capacity (pending T.graph (hasEdge w t b T)) := by
  let T := (prepare (child G w t) (tagged b)).value
  let W := PureTagResume.prices hn hm
  change Cached W T.graph T.capacity (pending T.graph (hasEdge w t b T))
  intro x skipped Q
  have away : T.vertex x≠w := by
    intro atGate
    apply skipped
    have point := T.vertex.injective (atGate.trans (gate_eq w t b).symm)
    exact List.mem_singleton.mpr point
  have h := T.scan_eq W (fun _ => BoundedQuery.exact_value hn hm) Q
  have old : W (child G w t) (tagged b)=base := base_eq
  rw [←h,old]
  exact remote _ away (T.originalFork Q)

end Multiflow.DoubleClique.Island.BridgeGateQueue
