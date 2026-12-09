import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Index the physical zero components only once. In a connected ordinary
core with any positive-price unit edge, every component meets such an edge. -/
namespace Multiflow.DoubleClique.CutParity

open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

theorem ZeroReach.trans {u v w} (h : ZeroReach G c u v) (g : ZeroReach G c v w) :
    ZeroReach G c u w := by
  induction g with
  | start _ => exact h
  | step _ e adj zero ord ih => exact .step ih e adj zero ord

theorem ZeroReach.symm {u v} (h : ZeroReach G c u v) : ZeroReach G c v u := by
  induction h with
  | start ord => exact .start ord
  | step prev e adj zero ord ih =>
    have earlier := zeroComponent_ordinary G c ((mem_zeroComponent G c).mpr prev)
    exact (ZeroReach.step (ZeroReach.start ord) e adj.symm zero earlier).trans ih

theorem zeroComponent_eq_of_mem {u v} (h : v ∈ zeroComponent G c u) :
    zeroComponent G c v = zeroComponent G c u := by
  have reach := (mem_zeroComponent G c).mp h
  ext w
  simp only [mem_zeroComponent]
  exact ⟨fun r => reach.trans r,fun r => reach.symm.trans r⟩

abbrev Component (G : Network n m) (c : Fin G.nE → ℕ) :=
  {U : Finset (Fin G.nV) // ∃ v, Ordinary G v ∧ U = zeroComponent G c v}

/-- Canonical ordinary root of a component represented by its physical
vertex set. This minimum is computable from the set alone. -/
def Component.minVertex (U : Component G c) : Fin G.nV :=
  U.val.min' (by
    obtain ⟨v,ov,h⟩ := U.property
    exact ⟨v,h.symm ▸ zeroComponent_self G c ov⟩)

theorem Component.minVertex_mem (U : Component G c) : U.minVertex ∈ U.val :=
  Finset.min'_mem _ _

theorem Component.minVertex_spec (U : Component G c) :
    Ordinary G U.minVertex ∧ zeroComponent G c U.minVertex = U.val := by
  have mem := U.minVertex_mem
  obtain ⟨v,ov,h⟩ := U.property
  rw [h] at mem
  exact ⟨zeroComponent_ordinary G c mem,(zeroComponent_eq_of_mem mem).trans h.symm⟩

noncomputable instance componentFintype : Fintype (Component G c) := Fintype.ofFinite _

/-- Terminals receive a dummy index. Only ordinary sleeve endpoints occur
in the incidence count. -/
noncomputable def place (fallback : Component G c) (v : Fin G.nV) : Component G c := by
  classical
  exact if h : Ordinary G v then ⟨_,v,h,rfl⟩ else fallback

theorem place_of_mem (fallback S : Component G c) {v} (h : v ∈ S.val) :
    place fallback v = S := by
  obtain ⟨u,_,hu⟩ := S.property
  rw [hu] at h
  have ord := zeroComponent_ordinary G c h
  apply Subtype.ext
  simpa [place,ord,hu] using zeroComponent_eq_of_mem h

def OrdinaryLink (G : Network n m) (c : Fin G.nE → ℕ) (u v : Fin G.nV) :=
  ∃ e, G.Joins e u v ∧ 0 < c e ∧ Ordinary G u ∧ Ordinary G v

theorem links_of_walk {u v} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v)
    (arms : ∀ e ∈ xs.map Prod.fst, 0 < c e ∧ Ordinary G (G.edge e).1 ∧ Ordinary G (G.edge e).2) :
    Relation.ReflTransGen (OrdinaryLink G c) u v := by
  induction xs generalizing u with
  | nil => exact walk ▸ Relation.ReflTransGen.refl
  | cons z xs ih =>
    have head := arms z.1 (by simp)
    have first : OrdinaryLink G c u z.2 := by
      refine ⟨z.1,walk.1,head.1,?_⟩
      rcases walk.1 with h|h
      · simpa only [h] using head.2
      · simpa only [h] using head.2.symm
    exact (ih walk.2 (fun e h => arms e (by simp [h]))).head first

theorem sleeve_on_each_component
    (connected : ∀ u v, Ordinary G u → Ordinary G v →
      Relation.ReflTransGen (OrdinaryLink G c) u v)
    (w : Fin G.nE) (wo : IsOrdinaryEdge G w) (wp : 0 < cutLength c w)
    (S : Component G c) :
    ∃ e : Fin G.nE, IsOrdinaryEdge G e ∧ 0 < cutLength c e ∧ 0 < c e ∧
      ((G.edge e).1 ∈ S.val ∨ (G.edge e).2 ∈ S.val) := by
  classical
  obtain ⟨u,ou,hu⟩ := S.property
  rw [hu]
  by_contra none
  have closed {a b} (ha : a ∈ zeroComponent G c u) (link : OrdinaryLink G c a b) :
      b ∈ zeroComponent G c u := by
    obtain ⟨e,adj,pos,oa,ob⟩ := link
    by_contra outside
    have price := positive_of_ordinary_crossing G c e adj ha outside ob
    rcases adj with f|f
    · exact none ⟨e,by rw [IsOrdinaryEdge,f]; exact ⟨oa,ob⟩,price,pos,Or.inl (by simpa [f] using ha)⟩
    · exact none ⟨e,by rw [IsOrdinaryEdge,f]; exact ⟨ob,oa⟩,price,pos,Or.inr (by simpa [f] using ha)⟩
  have all {v} (ov : Ordinary G v) : v ∈ zeroComponent G c u := by
    have path := connected u v ou ov
    induction path with
    | refl => exact zeroComponent_self G c ou
    | tail _ step ih => exact closed (ih step.choose_spec.2.2.1) step
  exact wp.ne' (zero_of_internal_edge G c u w (all wo.1) (all wo.2))

theorem links_of_positive_walk {u v} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v)
    (start : Ordinary G u) (sites : ∀ w ∈ xs.map Prod.snd, Ordinary G w)
    (edges : ∀ e ∈ xs.map Prod.fst, 0 < c e) :
    Relation.ReflTransGen (OrdinaryLink G c) u v := by
  induction xs generalizing u with
  | nil => exact walk ▸ Relation.ReflTransGen.refl
  | cons z xs ih =>
    have next := sites z.2 (by simp)
    have first : OrdinaryLink G c u z.2 := ⟨z.1,walk.1,edges _ (by simp),start,next⟩
    exact (ih walk.2 next (fun w h => sites w (by simp [h])) (fun e h => edges e (by simp [h]))).head first

end Multiflow.DoubleClique.CutParity
