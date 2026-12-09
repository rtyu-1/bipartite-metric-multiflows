import Multiflow.Existence.InternalEdges.DoubleCliqueHalfObstruction
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryMassTags
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLabeledCut

/-! Choose one actual labeled test network for every physical component
of the same priced obstruction. The common half profile has witnesses
on all these networks, including strict slack on internal nonloops. -/
namespace Multiflow.DoubleClique.Island

open CutParity CutParity.Restriction PortGeometry SignedRows
variable {n m : ℕ}

/-- Assumptions used by the component LPs and the rank argument. A
normalized obstruction supplies them, as does an actual frozen sweep. -/
structure PricedCore (n m : ℕ) extends UnitCore n m where
  one : ∀ e, c e = 1
  core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)
  halves : ∀ F : Stock G, Optimal G c F → ∀ e, IsOrdinaryEdge G e → 0 < cutLength c e →
    tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
    tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2
  centerStocks : ∀ x (ord : Ordinary G x) fallback, (∀ f ∈ minimizers G c, f.val x = .center) →
    StrictLocalOptimum c x ord (centerLabel c (zeroComponent G c x) fallback) .center
  pooledStocks : ∀ x (ord : Ordinary G x) f, f ∈ minimizers G c → ∀ a b, f.val x = .midpoint a b →
    StrictLocalOptimum c x ord (pooledLabel c (zeroComponent G c x) a b) (pooledSite c x a b)
  sleeve_on_boundary : ∀ S : Component G c, ∃ e, IsOrdinaryEdge G e ∧ 0 < cutLength c e ∧ 0 < c e ∧
    ((G.edge e).1 ∈ S.val ∨ (G.edge e).2 ∈ S.val)

instance : Coe (PricedFailure n m) (PricedCore n m) :=
  ⟨fun B => ⟨⟨B.G,B.c,B.normal⟩,B.one,B.core,B.halves,B.centerStocks,B.pooledStocks,B.sleeve_on_boundary⟩⟩

variable (B : PricedCore n m)

inductive ChosenSite (v : Fin B.G.nV) (fallback : Terminal n m) :
    {p q : ℕ} → (Fin B.G.nE → Bool → Terminal p q) → Site p q → Prop where
  | center (h : ∀ f ∈ minimizers B.G B.c, f.val v = .center) :
    ChosenSite v fallback (centerLabel B.c (zeroComponent B.G B.c v) fallback) .center
  | midpoint (a : Fin n) (b : Fin m) (h : ∃ f ∈ minimizers B.G B.c, f.val v = .midpoint a b) :
    ChosenSite v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b)

structure ComponentTest (U : Component B.G B.c) (fallback : Terminal n m) where
  base : Fin B.G.nV
  ordinary : Ordinary B.G base
  vertices : U.val = zeroComponent B.G B.c base
  p : ℕ
  q : ℕ
  label : Fin B.G.nE → Bool → Terminal p q
  site : Site p q
  chosen : ChosenSite B base fallback label site
  strictStock : StrictLocalOptimum B.c base ordinary label site
  tags : MassTags B.toUnitCore U.val label

theorem componentTest_exists (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (U : Component B.G B.c) (fallback : Terminal n m) :
    Nonempty (ComponentTest B U fallback) := by
  classical
  obtain ⟨v,ord,hu⟩ := U.property
  have core := fun x hx f hf => B.core f hf x hx
  by_cases center : ∀ f ∈ minimizers B.G B.c, f.val v = .center
  · refine ⟨⟨v,ord,hu,n,m,_,_,.center center,B.centerStocks v ord fallback center,?_⟩⟩
    rw [hu]
    obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price B.c (dual _)
    apply center_mass_tags_of_traffic B.toUnitCore hn hm dual core F opt _ v fallback
    intro e b
    obtain ⟨red,blue⟩ := B.halves F opt e.val e.property.1 e.property.2.1
    cases b <;> norm_num [red,blue]
  · push_neg at center
    obtain ⟨f,hf,off⟩ := center
    have h : ∃ a b, f.val v = .midpoint a b := by
      have cs := B.core f hf v ord
      generalize eq : f.val v = s at cs off ⊢
      cases cs with
      | center => exact (off rfl).elim
      | midpoint a b => exact ⟨a,b,rfl⟩
    obtain ⟨a,b,h⟩ := h
    refine ⟨⟨v,ord,hu,2,2,_,_,.midpoint a b ⟨f,hf,h⟩,B.pooledStocks v ord f hf a b h,?_⟩⟩
    rw [hu]
    exact obstruction_pooled_mass_tags B.toUnitCore (dual B.G) core v a b

namespace ComponentTest

variable {B} {U : Component B.G B.c} {fallback : Terminal n m} (T : ComponentTest B U fallback)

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

end ComponentTest

theorem simultaneous_component_tests (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (fallback : Terminal n m) :
    ∃ T : (U : Component B.G B.c) → ComponentTest B U fallback,
      ∀ U, (T U).network.routes (fun _ => 1/2) := by
  let T := fun U => Classical.choice (componentTest_exists B hn hm dual U fallback)
  exact ⟨T,fun U => (T U).half_routes⟩

end Multiflow.DoubleClique.Island
