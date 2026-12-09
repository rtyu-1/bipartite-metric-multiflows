import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyCenters
import Multiflow.Center.Configuration.DoubleCliqueExtendedCentersAssembly

/-! The same explicit original-network assembly works in the half-grid
case after expanding the local flows into units. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing
open scoped Classical

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good) (atom : D.Atomic)
  (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
  (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
  (terminal : D.TerminalLinks (sleeve := sleeve) classify)
  (entrance : ∀ i, entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) i =
    D.extendedSource M classify i)

include atom traffic in
theorem physicalAssembly_onGrid :
    OnGrid 2 (routeStock (D.physicalAssembly M classify crossings dual original terminal entrance).journeys) := by
  apply Assembly.onGrid_of_unit_branches
  · exact D.atomic_prob M atom traffic classify crossings terminal
  · intro j
    exact D.atomic_centerGrid M atom traffic classify j.val

include atom traffic in
theorem gridOpt_of_physicalAssembly
    (cap : ∀ e, (D.physicalAssembly M classify crossings dual original terminal entrance).edgeMass e ≤ c e)
    (full : ∀ e, 0 < cutLength c e →
      (D.physicalAssembly M classify crossings dual original terminal entrance).edgeMass e = c e) :
    GridOpt G c 2 := by
  let P := D.physicalAssembly M classify crossings dual original terminal entrance
  obtain ⟨scale,admissible,_⟩ := all_minimizers_price c dual
  exact ⟨_,(P.optimal scale c admissible cap full).1,
    D.physicalAssembly_onGrid M atom traffic classify crossings dual original terminal entrance⟩

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
