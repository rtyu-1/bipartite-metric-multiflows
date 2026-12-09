import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
import Multiflow.Existence.Reassembly.DoubleCliqueComponentRounding
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartComplete

/-! Round a connected, nonempty frozen cut by solving the actual local
small-part networks, then match their half-unit paths on physical edges. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Restriction PortGeometry SignedRows GeneratorAssembly EdgePriceQuery
open scoped Classical

variable {n m : ℕ} (B : Instance n m)

abbrev Connected := ∀ u v, Ordinary B.G u → Ordinary B.G v →
  Relation.ReflTransGen (OrdinaryLink B.G B.c) u v

variable (normal : UnitFour B.G B.c) (connected : Connected B) (nonempty : B.cut ≠ [])

private def pricedCore (dual : PinnedDuality B.G) : PricedCore n m where
  toUnitCore := ⟨B.G,B.c,normal⟩
  one := B.one
  core := B.core
  halves F opt e ord price := B.frozen.2.1 F opt e ((B.frozen.1 e).2
    ⟨ord,by rw [B.one]; decide,price⟩)
  centerStocks v hv := (strictLocal B dual v hv).1
  pooledStocks v hv := (strictLocal B dual v hv).2
  sleeve_on_boundary U := by
    obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil B.cut nonempty
    obtain ⟨ord,_,price⟩ := (B.frozen.1 e).1 mem
    exact sleeve_on_each_component connected e ord price U

variable (dual : PinnedDuality B.G)
variable {fallback : Terminal n m}

private def blockOf {U : Component B.G B.c} (t : ComponentTest (pricedCore B normal connected nonempty dual) U fallback) : Block B U fallback where
  base := t.base
  ordinary := t.ordinary
  vertices := t.vertices
  p := t.p
  q := t.q
  label := t.label
  site := t.site
  shape := by
    obtain ⟨v,ord,verts,p,q,label,s,chosen,strict,tags⟩ := t
    cases chosen with
    | center h => exact .center h
    | midpoint a b h => exact .midpoint a b h

variable (T : (U : Component B.G B.c) → ComponentTest (pricedCore B normal connected nonempty dual) U fallback)

private theorem sewTests (nd : NoSleeves.NoDirect B.c) (x : Sleeve (pricedCore B normal connected nonempty dual).toUnitCore → ℝ)
    (_box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (routes : ∀ U, (T U).network.routes x) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e : Sleeve (pricedCore B normal connected nonempty dual).toUnitCore,
      tagColorLoad S e.val (fun r => terminalBlue r.src) false = x e := by
  classical
  let P (e : Fin B.G.nE) := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  let y := extendShare (selectEdge P) x
  have mark : (fun e => decide (P e)) = pricedSleeve B.c := by
    funext e
    simp [P,pricedSleeve,IsOrdinaryEdge,Ordinary,B.one,and_comm,and_left_comm,and_assoc]
  obtain ⟨S,opt,hit⟩ := real_stock B dual (fun U => blockOf B normal connected nonempty dual (T U)) nd y (by
    intro U
    have r := routes U
    rw [ComponentTest.network,cutTest_routes] at r
    change Reaches _ (shareCap B.G B.c _ _ (fun e => decide (P e)) y)
      ((zeroComponentIsland B.G B.c (T U).base (T U).ordinary (T U).label).constantRow (T U).site
        (shareCap B.G B.c _ _ (fun e => decide (P e)) y)) at r
    rw [mark] at r
    exact r)
  refine ⟨S,opt,fun e => ?_⟩
  have mem := (B.frozen.1 e.val).2 ⟨e.property.1,e.property.2.2,e.property.2.1⟩
  simpa [y,extendShare,selectEdge,show P e.val from e.property] using hit e.val mem

private theorem componentDuality {K' : PricedCore n m} {U : Component K'.G K'.c}
    (t : ComponentTest K' U fallback) (hn : 2 ≤ n) (hm : 2 ≤ m) : PinnedDuality t.network.graph := by
  rcases t with ⟨v,ord,verts,p,q,label,site,chosen,stock,tags⟩
  cases chosen with
  | center => exact pinned_minmax _ (show 0 < n by omega) (show 0 < m by omega)
  | midpoint => exact pinned_minmax _ (by decide : 0 < 2) (by decide : 0 < 2)

private theorem smallBound {r : ℕ} (hr : 0 < r) (backend : (G : Network 2 r) → (Fin G.nE → ℕ) → Answer G)
    (checked : ∀ G c, (backend G c).check c = true) : EulerBound 2 r 1 := by
  apply eulerBound_iff_unitFour.mpr
  intro H d norm
  let F := TwoSide.SmallPartDriver.construct hr backend checked H d norm
  exact ⟨interpret 1 F.val,F.property⟩

/-- The parent stock consists of the journeys assembled from integral
component records. The only optimizer interface supplies checked value
answers on normalized small-part recursive subproblems. -/
noncomputable def construct (hn : 2 ≤ n) (hm : 2 ≤ m)
    (nd : NoSleeves.NoDirect B.c)
    (backend : (r : ℕ) → (G : Network 2 r) → (Fin G.nE → ℕ) → Answer G)
    (checked : ∀ r G c, (backend r G c).check c = true) :
    {F : Stock B.G // Optimal B.G B.c F ∧ OnGrid 2 F} := by
  classical
  let dual := fun G : Network n m => pinned_minmax G (by omega) (by omega)
  let actualCore := pricedCore B normal connected nonempty (dual B.G)
  let fallback : Terminal n m := .inl ⟨0,by omega⟩
  let T := (simultaneous_component_tests actualCore hn hm dual fallback).choose
  let blocks := fun U => blockOf B normal connected nonempty (dual B.G) (T U)
  let localDual := fun U => componentDuality (T U) hn hm
  let pack := integral_components_of_sewing actualCore T hn hm dual localDual
    (smallBound (by omega) (backend m) (checked m))
    (smallBound (by omega) (backend n) (checked n))
    (smallBound (by decide) (backend 2) (checked 2))
    (sewTests B normal connected nonempty (dual B.G) T nd)
  let F := pack.choose
  let opt := fun U => (pack.choose_spec U).1
  let grid := fun U => (pack.choose_spec U).2.1
  let localPackets := packets B (dual B.G) blocks F opt grid
  exact ⟨interpret 2 localPackets.readCounts,localPackets.readCounts_correct (dual B.G) nd⟩

end Multiflow.DoubleClique.Island.Frozen
