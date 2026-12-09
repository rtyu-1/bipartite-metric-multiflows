import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits
import Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds

/-! Warm and contracted-bank pricing inside an actual mixed frame, with one
common bound in the encoding size of the original input. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder
open private classified from Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits

/-- The actual callback list after compacting the active terminals of a
selected component with an empty cut. -/
noncomputable def componentCalls {root : RootCall} {N f : ℕ} (centers : MixedSharp.Classification)
    (p : Invocation root N (f+1)) (x : Component (@centers) p) (empty : x.data.cut=[]) :=
  (emptyRowsWithCalls (@centers) p.frame.largeRed p.frame.largeBlue x.leaf.price x.data
    x.noDirect x.reach empty (fun s smaller q =>
      bridgeNext (parent:=p.frame) p.short p.room p.history (@continuation root N f (@centers)) s
        (smaller.trans_le (x.price.trans (endpoint (@centers) p).cheaper)) q)).calls

private theorem compact_bounds {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (G : Network a b) :
    3≤(ActiveTerminals.prepare G 3 3).value.red ∧ 3≤(ActiveTerminals.prepare G 3 3).value.blue := by
  simpa only [Nat.min_eq_left ha,Nat.min_eq_left hb] using ActiveTerminals.part_bounds G 3 3

/-- All warm tests, followed by each gate test recorded at a selected
component's bridge. Both bounds use the same original input polynomial
at every recursion depth. -/
theorem original :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ)
      (root : RootCall),
      (root∈generalCalls ha hb G c ∨ ∃ even : InnerEuler G c,
        root∈finishCalls ha hb G c even (RoundedOriginalSolver.certificate ha hb c)) →
      ∀ (centers : MixedSharp.Classification) {f : ℕ}
        (p : Invocation root (GeneratorChannels.inputSize root.graph) (f+1)),
      Reached (@centers) (initial root) p →
      let W := C*(InputPolynomial.input G c)^k
      (∀ q∈(survey (@centers) p).2.sites.out.flatMap RoundedRankedWarm.queries,
        PricingRunWrites.Endpoint q.1 q.2 W) ∧
      ∀ (x : Component (@centers) p) (empty : x.data.cut=[])
        (cut : BridgeBatchSearch.Cut (shoreGraph x.leaf.graph)),
        let dims := compact_bounds p.frame.largeRed p.frame.largeBlue x.leaf.graph
        localBridge dims.1 dims.2 (shoreGraph x.leaf.graph) x.leaf.capacity x.leaf.price=some cut →
        ∀ side t, BridgeCallbackVisits.Call.gate side t ∈ componentCalls (@centers) p x empty →
        let left := first (scores (G:=shoreGraph x.leaf.graph) x.leaf.capacity cut.edge cut.side).value
        let g := if side then !left else left
        let H := GateQuery.contract (shoreGraph x.leaf.graph) (gateVertex cut.edge g) t
        let physical := BridgeRouting.bankCapacity (G:=shoreGraph x.leaf.graph) x.leaf.capacity cut.edge cut.side g
        ∀ cached : Fin x.leaf.graph.nE→ℕ, cached=physical → PricingRunWrites.Endpoint H cached W := by
  obtain ⟨C,k,all⟩ := PricingRunWrites.original
  refine ⟨C,k,?_⟩
  intro a b ha hb G c root firstCall centers f p reached
  refine ⟨?_,?_⟩
  · intro q belongs
    obtain ⟨s,_,atSite⟩ := List.mem_flatMap.mp belongs
    exact (all ha hb G c).2 root firstCall p.history (classified p.frame s q atSite)
  · intro x empty cut dims _selected side t _called left g H physical cached bank
    rw [bank]
    exact (all ha hb G c).2 root firstCall p.history
      (.activeBank x.data (x.price.trans (endpoint (@centers) p).cheaper) cut.edge cut.side g _ t)

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
