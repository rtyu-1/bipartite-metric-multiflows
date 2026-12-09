import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateQueue

/-! Transport three chord tests and the physical pending gate across a change of
terminal arities. All edge slots remain in order. The transfer theorem is
proof-only, and the queue constructor reads one endpoint on the compact graph. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View
open ForkValueScan PersistentForkLoop OptimizedPricing
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
variable {n m : ℕ} {G : Network n m} (T : View G) {c : Fin G.nE → ℕ}

private theorem left (e : Fin G.nE) : T.vertex (T.graph.edge e).1=(G.edge e).1 :=
  congrArg Prod.fst (T.edges e)

private theorem right (e : Fin G.nE) : T.vertex (T.graph.edge e).2=(G.edge e).2 :=
  congrArg Prod.snd (T.edges e)

private def physicalFork {v : Fin T.graph.nV} (Q : FourFork T.graph c v) : FourFork G c (T.vertex v) where
  ordinary := (T.ordinary v).mp Q.ordinary
  arm := Q.arm
  neighbor i := T.vertex (Q.neighbor i)
  away i h := Q.away i (T.vertex.injective h)
  live := Q.live
  joined i := by
    have h := Q.joined i
    change T.endpoints (Q.arm i)=_ ∨ T.endpoints (Q.arm i)=_ at h
    rcases h with h|h
    · exact .inl ((T.edges _).symm.trans (congrArg (Prod.map T.vertex T.vertex) h))
    · exact .inr ((T.edges _).symm.trans (congrArg (Prod.map T.vertex T.vertex) h))
  cover e pos inc := by
    apply Q.cover e pos
    rcases inc with h|h
    · exact .inl (T.vertex.injective ((T.left e).trans h))
    · exact .inr (T.vertex.injective ((T.right e).trans h))

/-- Every compact fork query represents precisely the same two chords and
capacities on the graph with the original terminal names. -/
private def chordView {v : Fin T.graph.nV} (Q : FourFork T.graph c v) (i : Fin 3) :
    View (queryGraph ((T.physicalFork Q).permuted (permutation i))) where
  red := T.red
  blue := T.blue
  size := T.size
  redTag := T.redTag
  blueTag := T.blueTag
  vertex := T.vertex
  endpoints := (queryGraph (Q.permuted (permutation i))).edge
  edges j := by
    refine Fin.addCases (fun e => ?_) (fun p => ?_) j
    · simpa only [queryGraph,Fin.addCases_left] using T.edges e
    · simp only [queryGraph,View.graph,Fin.addCases_right]
      rfl
  terminal := T.terminal
  commute := T.commute
  represented := T.represented

private theorem chordCapacity {v : Fin T.graph.nV} (Q : FourFork T.graph c v) (i : Fin 3) :
    queryCapacity ((T.physicalFork Q).permuted (permutation i))=queryCapacity (Q.permuted (permutation i)) := by
  funext j
  refine Fin.addCases (fun e => ?_) (fun _ => ?_) j
  · have eqv (y : Fin T.graph.nV) : (T.vertex y=T.vertex v) ↔ y=v := ⟨fun h => T.vertex.injective h,congrArg T.vertex⟩
    simp only [queryCapacity,Fin.addCases_left,ForkRows.kept,← T.left e,← T.right e,ne_eq,eqv]
  · simp only [queryCapacity,View.graph,Fin.addCases_right]

theorem physical_price (hn : 0<n) (hm : 0<m) (hr : 0<T.red) (hb : 0<T.blue) (d : Fin G.nE → ℕ) :
    PureTagResume.prices hn hm G d=PureTagResume.prices hr hb T.graph d := by
  obtain ⟨F,opt,localPrice⟩ := (BoundedQuery.physical_optimum (G:=T.graph) hr hb d).1
  have originalPrice := optimal_value (PureTagResume.prices hn hm) (fun _ => BoundedQuery.exact_value hn hm)
    (pinned_minmax G hn hm) ((T.optimal d F).mpr opt)
  rw [T.score] at originalPrice
  exact_mod_cast originalPrice.trans localPrice.symm

theorem physical_scan (hn : 0<n) (hm : 0<m) (hr : 0<T.red) (hb : 0<T.blue) (base : ℕ)
    {v : Fin T.graph.nV} (Q : FourFork T.graph c v) :
    queryScan (PureTagResume.prices hn hm) base (T.physicalFork Q) =
      queryScan (PureTagResume.prices hr hb) base Q := by
  unfold queryScan
  apply congrArg (choose base)
  funext i
  let U := T.chordView Q i
  have price := U.physical_price hn hm hr hb (queryCapacity ((T.physicalFork Q).permuted (permutation i)))
  exact price.trans (congrArg (PureTagResume.prices hr hb (queryGraph (Q.permuted (permutation i))))
    (T.chordCapacity Q i))

/-- Reindexing preserves a known failed fork at every vertex except the same
single gate, even though the two scalar procedures use different arities. -/
theorem gate_cached (hn : 0<n) (hm : 0<m) (hr : 0<T.red) (hb : 0<T.blue) (live : 0<G.nE)
    (cache : Cached (PureTagResume.prices hn hm) G c (BridgeGateQueue.pending G live)) :
    Cached (PureTagResume.prices hr hb) T.graph c (BridgeGateQueue.pending T.graph live) := by
  intro v omitted Q
  rw [← T.physical_price hn hm hr hb,← T.physical_scan hn hm hr hb]
  apply cache _ _ (T.physicalFork Q)
  intro mem
  apply omitted
  exact List.mem_singleton.mpr (T.vertex.injective
    ((List.mem_singleton.mp mem).trans (T.left (BridgeGateQueue.lastSlot G live)).symm))

end Multiflow.DoubleClique.Island.ActiveTerminals.View
