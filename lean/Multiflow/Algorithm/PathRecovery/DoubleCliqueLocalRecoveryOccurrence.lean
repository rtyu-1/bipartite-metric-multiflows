import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryClass
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid

/-! A positive occurrence in any target-attaining stock yields a classified
physical record, including when its capacities are arbitrary real shares. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Island Island.PortGeometry
variable {n m k : ℕ} (B : NormalizedObstruction n m k) (hk : 0 < k)
  (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
  (positive : ∀ e, 0 < B.c e)
  (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
  (base : Fin B.G.nV) (ord : Ordinary B.G base)

include hk hn hm dual positive core

/-- Classification for an actual positive local occurrence of the
all-center model. Its recovered neutral ports have distinct true roots. -/
theorem obstruction_center_occurrence (fallback : Terminal n m)
    (center : ∀ f ∈ minimizers B.G B.c, f.val base = .center) :
    let U := zeroComponent B.G B.c base
    let label := centerLabel B.c U fallback
    let J := localNetwork B.G U label
    ∀ (C : Fin J.nE → ℝ) (F : Stock J), (∀ z ∈ F, 0 ≤ z.2) → (∀ e, load F e ≤ C e) →
      (zeroComponentIsland B.G B.c base ord label).constantRow .center C ≤ value F →
      ∀ {r w}, (r,w) ∈ F → 0 < w → SegmentClass B.c (segmentOf r) := by
  dsimp only
  intro C F nn cap tight r w mem pos
  have pay := local_route_pays _ _ ⟨base,zeroComponent_self B.G B.c ord⟩
    (zeroComponent_connected B.G B.c base) .center C F nn cap tight mem pos
  exact classify_center_route fallback (dual B.G) center
    (obstruction_arm_witness B hk hn hm dual positive core) r pay

/-- Classification for an actual positive local occurrence of the
midpoint model, using a chosen midpoint coordinate of an optimal label.
The two true-terminal cross arms can occur only in a pure component. -/
theorem obstruction_pooled_occurrence (f : Pinned B.G) (hf : f ∈ minimizers B.G B.c)
    (a : Fin n) (d : Fin m) (mid : f.val base = .midpoint a d) :
    let U := zeroComponent B.G B.c base
    let label := pooledLabel B.c U a d
    let site := pooledSite B.c base a d
    let J := localNetwork B.G U label
    ∀ (C : Fin J.nE → ℝ) (F : Stock J), (∀ z ∈ F, 0 ≤ z.2) → (∀ e, load F e ≤ C e) →
      (zeroComponentIsland B.G B.c base ord label).constantRow site C ≤ value F →
      ∀ {r w}, (r,w) ∈ F → 0 < w → SegmentClass B.c (segmentOf r) := by
  dsimp only
  intro C F nn cap tight r w mem pos
  have pay := local_route_pays _ _ ⟨base,zeroComponent_self B.G B.c ord⟩
    (zeroComponent_connected B.G B.c base) (pooledSite B.c base a d) C F nn cap tight mem pos
  exact classify_pooled_route (dual B.G) core f hf mid
    (obstruction_arm_witness B hk hn hm dual positive core) r pay

end Multiflow.DoubleClique.CutParity.Recovery
