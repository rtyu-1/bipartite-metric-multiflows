import Multiflow.Center.AdjacentVertices.DoubleStarExteriorCosts
import Multiflow.Center.AdjacentVertices.DoubleStarLocalCases

/-! Turn the one-third modifications and split pairings into every local
extension inequality used by the certificate. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior.Layout
open Island DoubleStar
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}

theorem one_physical_glue (L : Layout B.G B.c v w 2 4)
    (dual : ∀ G : Network n m, PinnedDuality G)
    (far : ∀ i t, L.portVertex i ≠ B.G.terminal t)
    (r t : Terminal n m) (arms : L.armSide = ![false,true])
    (roots : L.armRoot = ![r,t]) (sides : L.portSide = ![false,false,true,true])
    (x y z b h j : Site n m)
    (leftSplit : ∀ A B C D u (g : Fin 3),
      -(splitBill (natural r) A B [natural t,C,D] g.val u : ℤ) ≤ 3*L.listPrice [A,B,C,D])
    (rightSplit : ∀ A B C D u (g : Fin 3),
      -(splitBill (natural t) C D [natural r,A,B] g.val u : ℤ) ≤ 3*L.listPrice [A,B,C,D]) :
    ∀ row, row.length = 4 → ∀ g u v,
      -(extension [natural r,x,y,z,natural t,b,h,j] row g u v : ℤ) ≤ 3*L.listPrice row := by
  apply one_glue _ _ _ _ _ _ _ _ _ _ leftSplit rightSplit
  intro A B C D g u v
  rw [←L.kept_one_one r t arms roots sides A B C D u v g]
  exact L.keep_lower dual far _ _ _ _

theorem two_physical_glue (L : Layout B.G B.c v w 3 3)
    (dual : ∀ G : Network n m, PinnedDuality G)
    (far : ∀ i t, L.portVertex i ≠ B.G.terminal t)
    (r t t' : Terminal n m) (arms : L.armSide = ![false,true,true])
    (roots : L.armRoot = ![r,t,t']) (sides : L.portSide = ![false,false,true])
    (x y z a : Site n m)
    (leftSplit : ∀ A B C u (g : Fin 3),
      -(splitBill (natural r) A B [natural t,natural t',C] g.val u : ℤ) ≤ 3*L.listPrice [A,B,C]) :
    ∀ row, row.length = 3 → ∀ g u v,
      -(extension [natural r,x,y,z,natural t,natural t',a] row g u v : ℤ) ≤ 3*L.listPrice row := by
  apply two_glue _ _ _ _ _ _ _ _ _ leftSplit
  intro A B C g u v
  rw [←L.kept_one_two r t t' arms roots sides A B C u v g]
  exact L.keep_lower dual far _ _ _ _

end Multiflow.DoubleClique.DoubleStarExterior.Layout
