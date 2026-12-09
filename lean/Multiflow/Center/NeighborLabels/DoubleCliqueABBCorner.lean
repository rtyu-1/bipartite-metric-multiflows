import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerCompact
import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerCheck

/-! The all-half corner inequality at an ABB arm, with arbitrary terminal sets. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
open SingleArm SitePrice
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

theorem inequality (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i : Fin 3) (c b d : Terminal n m)
    (same : dist s c = 2) (oppB : dist s b = 1) (oppD : dist s d = 1) (distinct : b≠d)
    (hx : S.price (barrierRow s c i) = -2)
    (hy : S.price (barrierRow s b (i+1)) = -2)
    (hz : S.price (barrierRow s d (i+2)) = -2) (U : Row n m) (z : Site n m) :
    0 ≤ 2*S.price U + (2*siteDist z (natural s) + siteDist z (U i) +
      siteDist z (U (i+1)) + siteDist z (U (i+2)) : ℕ) :=
  inequality_of_check S hn hm dual i c b d U hx hy hz
    (universal s c b d same oppB oppD distinct _) z

end Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
