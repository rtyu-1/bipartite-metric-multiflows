import Multiflow.Existence.InternalEdges.DoubleCliqueComponentTests

/-! The graph, actual root labels, and one locally strict stock needed to
generate the active balance rows of a component. -/
namespace Multiflow.DoubleClique.Island
open CutParity CutParity.Restriction PortGeometry SignedRows
variable {n m : ℕ}

structure LayoutCore (n m : ℕ) extends UnitCore n m where
  one : ∀ e, c e = 1
  core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)

/-- Forget uniqueness of optimal sleeve shares. -/
def PricedCore.layout (B : PricedCore n m) : LayoutCore n m := ⟨B.toUnitCore,B.one,B.core⟩

variable (B : LayoutCore n m)

inductive LayoutSite (v : Fin B.G.nV) (fallback : Terminal n m) :
    {p q : ℕ} → (Fin B.G.nE → Bool → Terminal p q) → Site p q → Prop where
  | center (h : ∀ f ∈ minimizers B.G B.c, f.val v = .center) :
    LayoutSite v fallback (centerLabel B.c (zeroComponent B.G B.c v) fallback) .center
  | midpoint (a : Fin n) (b : Fin m) (h : ∃ f ∈ minimizers B.G B.c, f.val v = .midpoint a b) :
    LayoutSite v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b)

structure LayoutTest (U : Component B.G B.c) (fallback : Terminal n m) where
  base : Fin B.G.nV
  ordinary : Ordinary B.G base
  vertices : U.val = zeroComponent B.G B.c base
  p : ℕ
  q : ℕ
  label : Fin B.G.nE → Bool → Terminal p q
  site : Site p q
  chosen : LayoutSite B base fallback label site
  strictStock : StrictLocalOptimum B.c base ordinary label site
  tags : MassTags B.toUnitCore U.val label

namespace LayoutTest
variable {B} {U : Component B.G B.c} {fallback : Terminal n m} (T : LayoutTest B U fallback)

noncomputable def network : TestNetwork (Sleeve B.toUnitCore) := by
  classical
  let P (e : Fin B.G.nE) := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  exact cutTest B.G B.c (zeroComponent B.G B.c T.base) T.label (fun e => decide (P e))
    (selectEdge P) (zeroComponentIsland B.G B.c T.base T.ordinary T.label) T.site

theorem half_routes : T.network.routes (fun _ => 1/2) := by
  classical
  unfold network
  rw [cutTest_half]
  obtain ⟨F,opt,eq,_⟩ := T.strictStock
  exact ⟨F,opt.1.1,opt.1.2,eq.ge⟩

end LayoutTest

variable {P : PricedCore n m} {v : Fin P.G.nV} {fallback : Terminal n m}
  {p q : ℕ} {labels : Fin P.G.nE → Bool → Terminal p q} {site : Site p q}

theorem ChosenSite.toLayout (s : ChosenSite P v fallback labels site) : LayoutSite P.layout v fallback labels site := by
  cases s with
  | center h => exact .center h
  | midpoint a b h => exact .midpoint a b h

/-- The old rigid component uses exactly the same vertex, labels, and test rows. -/
def ComponentTest.toLayout {U : Component P.G P.c} (T : ComponentTest P U fallback) :
    LayoutTest P.layout U fallback :=
  ⟨T.base,T.ordinary,T.vertices,T.p,T.q,T.label,T.site,T.chosen.toLayout,T.strictStock,T.tags⟩

end Multiflow.DoubleClique.Island
