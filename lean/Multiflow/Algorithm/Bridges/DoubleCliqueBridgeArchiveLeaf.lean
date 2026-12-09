import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreArchive
import Multiflow.Center.Configuration.DoubleCliqueCenterDecision

/-! A compact connected frozen input with empty boundary and a rejected
midpoint test has exactly the singleton center required by the bridge
constructor. Its archived information suffices to dispatch the actual
detected bridge without repeating fork, tag or midpoint probes. -/
namespace Multiflow.DoubleClique.Island.BridgeArchiveLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing LiveCore CutParity NoSleeves
open private append_walk from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

theorem connected_of_reach (reach : ∀ u v, Ordinary G u → Ordinary G v →
    Relation.ReflTransGen (OrdinaryLink G c) u v) : Connected c := by
  have walks {u v} (path : Relation.ReflTransGen (OrdinaryLink G c) u v) :
      ∃ xs, G.WalksTo u xs v ∧ ∀ j∈xs.map Prod.fst,0<c j ∧ IsOrdinaryEdge G j := by
    induction path with
    | refl => exact ⟨[],rfl,by simp⟩
    | @tail v w prev step ih =>
      obtain ⟨xs,p,paid⟩ := ih
      obtain ⟨j,join,pos,ov,ow⟩ := step
      have ordinary : IsOrdinaryEdge G j := by
        rcases join with a|a <;> simp only [IsOrdinaryEdge,a] <;> first | exact ⟨ov,ow⟩ | exact ⟨ow,ov⟩
      refine ⟨xs++[(j,w)],append_walk xs _ p (show G.WalksTo v [(j,w)] w from ⟨join,rfl⟩),?_⟩
      intro i hi
      simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
      exact hi.elim (paid i) (fun eq => eq ▸ ⟨pos,ordinary⟩)
  exact fun u v ou ov => walks (reach u v ou ov)

theorem unique (hn : 0<n) (hm : 0<m) (base : ℕ) (data : FrozenInput G c base)
    (nd : NoDirect c) (conn : Connected c) (empty : data.cut=[])
    (miss : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ base=false) :
    minimizers G c = {SaturatedCenter.pin G} := by
  have absent : Absent c := by
    intro e pos u v
    by_contra nz
    have inside := (data.correct.1 e).2 ⟨⟨u,v⟩,pos,Nat.pos_of_ne_zero nz⟩
    simp [empty] at inside
  have price : BoundedQuery.value hn hm c=base := base_eq hn hm data.attained
  apply CenterDecision.unique_of_miss (BoundedQuery.value hn hm) (BoundedQuery.exact_value hn hm)
    c nd conn absent data.core ⟨0,hn⟩ ⟨0,hm⟩
  simpa only [price] using miss

/-- At this point the cheap shape readers have failed. A bridge hit yields
parent counts through strictly smaller compact child calls. An ordinary
graph without a bridge is passed to the separate center solver. -/
def run (hn : 2≤n) (hm : 2≤m) (base : ℕ) (data : FrozenInput G c base)
    (nd : NoDirect c) (reach : ∀ u v,Ordinary G u → Ordinary G v →
      Relation.ReflTransGen (OrdinaryLink G c) u v)
    (empty : data.cut=[])
    (miss : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ base=false)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G c → Work (BridgePacketRead.Table H d))
    (otherwise : BridgeSearch.scan G=none → BridgePacketRead.Table G c) : BridgePacketRead.Table G c :=
  let scan := BridgeBatchSearch.run G
  match hit : scan.hit with
  | none => otherwise (scan.miss hit)
  | some cut =>
    let connected := connected_of_reach reach
    (BridgeMassOrder.ofCut hn hm c data.normal nd (unique (by omega) (by omega) base data nd connected empty miss)
      data.one connected cut recur).value

end Multiflow.DoubleClique.Island.BridgeArchiveLeaf
