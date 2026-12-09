import Multiflow.Existence.InternalEdges.DoubleCliqueCutSearch
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyBridge
import Multiflow.Existence.Bridges.DoubleCliqueBranchParityBridgeless

/-! Find a bridge of the ordinary graph after direct terminal edges, zero
capacities and loops have been removed. The returned cut can be used with
the unique-center branch on the original physical graph. -/
namespace Multiflow.DoubleClique.Island.BridgeSearch
open CutSearch
variable {n m : ℕ}

def side (G : Network n m) (e : Fin G.nE) (v : Fin G.nV) : Bool :=
  decide (v ∈ component G [e] (G.edge e).1)

def separates (G : Network n m) (e : Fin G.nE) := !side G e (G.edge e).2

def scan (G : Network n m) : Option (Fin G.nE) :=
  (PositiveSweep.ordinaryEdges G).find? (separates G)

theorem closed (G : Network n m) (e j : Fin G.nE) (ne : j ≠ e) (ord : IsOrdinaryEdge G j) :
    side G e (G.edge j).1 = side G e (G.edge j).2 := by
  unfold side
  have iff := crosses_no_uncut G [e] (G.edge e).1 j ord (by simpa using ne)
  simp [iff]

theorem crosses (G : Network n m) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (hit : separates G e = true) : side G e (G.edge e).1 ≠ side G e (G.edge e).2 := by
  have start : side G e (G.edge e).1 = true := decide_eq_true (base_mem G _ _ ord.1)
  simpa [separates,start] using hit

theorem separates_iff (G : Network n m) (e : Fin G.nE) (ord : IsOrdinaryEdge G e) :
    separates G e = true ↔ OrdinaryBridge G e := by
  constructor
  · intro hit
    exact ⟨ord,side G e,crosses G e ord hit, closed G e⟩
  · rintro ⟨_,a,cross,stable⟩
    have miss : (G.edge e).2 ∉ component G [e] (G.edge e).1 := by
      intro reached
      apply cross
      exact (stays_on_side G [e] _ a
        (fun j keep oj => stable j (by simpa using keep) oj) _ reached).symm
    simp [separates,side,miss]

theorem miss_iff (G : Network n m) : scan G = none ↔ ¬ ∃ e, OrdinaryBridge G e := by
  rw [scan,List.find?_eq_none]
  constructor
  · rintro h ⟨e,bridge⟩
    exact h _ (PositiveSweep.mem_ordinaryEdges e |>.mpr bridge.1)
      ((separates_iff G e bridge.1).mpr bridge)
  · intro h e mem hit
    exact h ⟨e,(separates_iff G e ((PositiveSweep.mem_ordinaryEdges e).mp mem)).mp hit⟩

/-- Under the tested singleton center condition, the detected unit bridge
can be left entirely empty by an optimal saturated real stock. -/
theorem scan_hit_empty {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (nd : NoSleeves.NoDirect c)
    (single : minimizers G c = {SaturatedCenter.pin G}) (dual : PinnedDuality G)
    (e : Fin G.nE) (unit : c e = 1) (hit : scan G = some e) :
    ∃ F : Stock G, Optimal G c F ∧ SaturatedPairing G c F ∧ load F e = 0 := by
  have ord := (PositiveSweep.mem_ordinaryEdges e).mp (List.mem_of_find?_eq_some hit)
  exact empty_bridge_of_unique c even nd single dual e unit ord (side G e)
    (crosses G e ord (List.find?_some hit)) (closed G e)

end Multiflow.DoubleClique.Island.BridgeSearch
