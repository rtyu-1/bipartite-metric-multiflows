import Multiflow.Center.Configuration.DoubleCliquePositiveResidual
import Multiflow.Center.Configuration.DoubleCliqueCenterScanFacts

/-! The tests on the input component supply every field of the positive
central residual. Its network, capacities and four-port splits are the
original physical ones. -/
namespace Multiflow.DoubleClique.Island.CenterProgress.Input

open CutParity

/-- Record the failed split and bridge tests on this connected component. -/
def toResidual {n m : ℕ} (B : Input n m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (conn : NoSleeves.Connected B.c)
    (loops : ∀ v, Ordinary B.G v → ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v))
    (miss : BridgeSearch.scan B.G = none) {v : Fin B.G.nV} (ordinary : Ordinary B.G v) :
    PositiveCenterResidual n m where
  G := B.G
  c := B.c
  normal := B.normal
  one := B.one
  noDirect := B.noDirect
  conn := conn
  uniquePin := B.uniquePin
  saturated := B.saturated (dual B.G)
  strictRed := (B.root_balance ordinary).1
  strictBlue := (B.root_balance ordinary).2
  hypotheses := ({
    noLoop := loops
    noParallel := fun x ox => B.noParallel dual ox (loops x ox)
    twoOrdinary := fun _ D => B.two_ordinary_ports dual D miss
    noBridgeCut := fun e cut => (BridgeSearch.miss_iff B.G).mp miss ⟨e,cut⟩
    rejected := fun _ D S feas => B.rejected dual D S feas } : CenterScanFacts B.G B.c)

end Multiflow.DoubleClique.Island.CenterProgress.Input
