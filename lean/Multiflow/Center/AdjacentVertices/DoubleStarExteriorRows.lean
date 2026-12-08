import Multiflow.Center.AdjacentVertices.DoubleStarExteriorParity
import Multiflow.Center.AdjacentVertices.DoubleStarBounds

/-! List-indexed boundary prices for the finite certificate. In a valid row
there is exactly one entry for each exterior incidence. -/
namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.SitePrice DoubleStar
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

def atPort (row : List (Site n m)) (i : Fin d) : Site n m := row.getD i.val .center

noncomputable def Layout.listPrice (L : Layout G c v w a d) (row : List (Site n m)) : ℤ :=
  price c v w L.portVertex (reference G c) (atPort row)

private theorem atPort_zip (op : Site n m → Site n m → Site n m) (x y : List (Site n m))
    (xl : x.length = d) (yl : y.length = d) (i : Fin d) :
    atPort (List.zipWith op x y) i = op (atPort x i) (atPort y i) := by
  have ix : i.val < x.length := xl ▸ i.isLt
  have iy : i.val < y.length := yl ▸ i.isLt
  have iz : i.val < (List.zipWith op x y).length := by simp [xl,yl]
  simp [atPort,List.getElem?_eq_getElem iz,List.getElem?_eq_getElem ix,
    List.getElem?_eq_getElem iy,List.getElem_zipWith]

theorem Layout.list_uncross (L : Layout G c v w a d) (x y : List (Site n m))
    (xl : x.length = d) (yl : y.length = d) :
    2 * L.listPrice (rowMeet x y) + L.listPrice (rowJoin x y) + L.listPrice (rowJoin y x)
      ≤ 2 * (L.listPrice x + L.listPrice y) := by
  simp only [Layout.listPrice,rowMeet,rowJoin,funext (atPort_zip meet x y xl yl),
    funext (atPort_zip join x y xl yl),funext (atPort_zip join y x yl xl)]
  apply submodular

theorem Layout.list_parity (L : Layout G c v w a d) (even : InnerEuler G c)
    (row : List (Site n m)) (len : row.length = d) :
    L.listPrice row % 2 = rowParity row % 2 := by
  rw [Layout.listPrice,L.parity even]
  subst d
  have sum : (∑ i : Fin row.length, ExteriorPrice.midIndicator (atPort row i)) =
      (row.map ExteriorPrice.midIndicator).sum := by
    simp [atPort,List.getElem?_eq_getElem (Fin.isLt _), Fin.sum_univ_fun_getElem]
  rw [sum]
  unfold rowParity
  omega

/-- To use the certificate on a graph only the local modification and split
witness estimates remain; the exterior supplies its parity and uncrossing. -/
theorem Layout.localLaws (L : Layout G c v w a d) (even : InnerEuler G c)
    (pat : List (Site n m)) (arity : pat.length-4 = d)
    (costs : ∀ row, row.length=d → ∀ k u z,
      -(extension pat row k u z : ℤ) ≤ 3*L.listPrice row)
    (witnesses : ∀ z ∈ seedsFor pat, L.listPrice z.1 ≤ z.2) :
    LocalLaws pat L.listPrice :=
  ⟨fun r hr => L.list_parity even r (hr.trans arity),
   fun r hr => costs r (hr.trans arity), witnesses,
   fun x y hx hy => L.list_uncross x y (hx.trans arity) (hy.trans arity)⟩

end Multiflow.DoubleClique.DoubleStarExterior
