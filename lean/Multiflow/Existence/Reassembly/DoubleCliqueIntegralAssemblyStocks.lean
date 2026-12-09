import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyAtoms
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks

/-! Transfer explicitly rounded component stocks to the unit local
records and the physical half-unit matching used by the final assembly. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open scoped Classical
open Island LocalStocks
variable {n m : ℕ} (B : PricedFailure n m)

theorem atomic_component_stocks (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {fallback : Terminal n m} (T : (U : Component B.G B.c) → ComponentTest (B : PricedCore n m) U fallback)
    (F : (U : Component B.G B.c) → Stock (T U).network.graph)
    (data : ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      Optimal t.network.graph d (F U) ∧ OnGrid 1 (F U) ∧
        value (F U) = J.constantRow t.site (fun e => (d e : ℝ)) ∧
        ∀ e s, J.stub e = some s → load (F U) e = (d e : ℝ)) :
    ∃ D : LocalStocks B.G B.c, D.Atomic ∧ D.Saturated (marked B) (fun _ => 1/2) ∧
      (∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)) ∧
      ∃ M : D.SleeveMatching (marked B) (fun _ => 1/2) (marked_good B),
        ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2 := by
  obtain ⟨D,grid,sat,classes,_⟩ := integral_routed_stocks B hn hm dual T F data
  obtain ⟨E,atom,valid,classify⟩ := D.atomize grid sat classes
  exact ⟨E,atom,valid,fun r _ => classify r,E.atomicMatching (good := marked_good B) atom valid,
    E.atomicMatching_traffic (good := marked_good B) atom valid⟩

end Multiflow.DoubleClique.CutParity.Recovery
