import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks
import Multiflow.Existence.Reductions.DoubleCliqueStrictRounding

/-! Build the physical seam data from ordinary finite local LP outputs.
A local solution only has to meet the constant price with its listed paths. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Restriction CutParity.Recovery PortGeometry LocalStocks
open private rebase_class full_at_real_core from Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks

namespace BalancedCut

variable {n m : ℕ} (B : BalancedCut n m)

inductive Layout (v : Fin B.G.nV) (fallback : Terminal n m) :
    {p q : ℕ} → (Fin B.G.nE → Bool → Terminal p q) → Site p q → Prop where
  | center (h : ∀ f ∈ minimizers B.G B.c, f.val v = .center) :
    Layout v fallback (centerLabel B.c (zeroComponent B.G B.c v) fallback) .center
  | midpoint (a : Fin n) (b : Fin m) (h : ∃ f ∈ minimizers B.G B.c, f.val v = .midpoint a b) :
    Layout v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b)

structure Block (U : Component B.G B.c) (fallback : Terminal n m) where
  base : Fin B.G.nV
  ordinary : Ordinary B.G base
  vertices : U.val = zeroComponent B.G B.c base
  p : ℕ
  q : ℕ
  label : Fin B.G.nE → Bool → Terminal p q
  site : Site p q
  shape : Layout B base fallback label site

variable {B}
variable {U : Component B.G B.c} {fallback : Terminal n m}
namespace Block

noncomputable abbrev graph (T : Block B U fallback) := localNetwork B.G (zeroComponent B.G B.c T.base) T.label
noncomputable abbrev caps (T : Block B U fallback) := localCap B.G B.c (zeroComponent B.G B.c T.base) T.label
noncomputable abbrev island (T : Block B U fallback) := zeroComponentIsland B.G B.c T.base T.ordinary T.label

theorem exists_layout (U : Component B.G B.c) (fallback : Terminal n m) : Nonempty (Block B U fallback) := by
  obtain ⟨v,ord,verts⟩ := U.property
  by_cases h : ∀ f ∈ minimizers B.G B.c, f.val v = .center
  · exact ⟨⟨v,ord,verts,_,_,_,_,.center h⟩⟩
  · push_neg at h
    obtain ⟨f,hf,off⟩ := h
    have core := B.core f hf v ord
    generalize site : f.val v = s at core off
    cases core with
    | center => exact (off rfl).elim
    | midpoint a d => exact ⟨⟨v,ord,verts,2,2,_,_,.midpoint a d ⟨f,hf,site⟩⟩⟩

theorem strict (T : Block B U fallback) (dual : PinnedDuality B.G) :
    StrictLocalOptimum B.c T.base T.ordinary T.label T.site := by
  obtain ⟨v,ord,_,p,q,label,s,shape⟩ := T
  cases shape with
  | center h => exact (strictLocal B dual v ord).1 fallback h
  | midpoint a d w =>
    obtain ⟨f,hf,site⟩ := w
    exact (strictLocal B dual v ord).2 f hf a d site

/-- For a real solver at any share vector, a feasible flow meeting the
price target saturates all stubs and classifies each positive occurrence. -/
theorem paid (T : Block B U fallback) (dual : PinnedDuality B.G) (C : Fin T.graph.nE → ℝ)
    (F : Stock T.graph) (nn : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ i, load F i ≤ C i)
    (top : T.island.constantRow T.site C ≤ value F) :
    (∀ i t, T.island.stub i = some t → load F i = C i) ∧
      ∀ z ∈ F, 0 < z.2 → SegmentClass B.c (segmentOf z.1) := by
  obtain ⟨v,ord,_,p,q,label,s,shape⟩ := T
  have atCore : CoreSite s := by
    cases shape with
    | center => exact .center
    | midpoint =>
      unfold pooledSite
      split
      · exact .midpoint _ _
      · exact .center
  refine ⟨fun _ _ h => full_at_real_core _ _ atCore C F nn cap top h,?_⟩
  intro z mem pos
  have pay := local_route_pays _ _ ⟨v,zeroComponent_self B.G B.c ord⟩
    (zeroComponent_connected B.G B.c v) s C F nn cap top mem pos
  cases shape with
  | center h => exact classify_center_route fallback dual h (portWitness B dual) _ pay
  | midpoint a b w =>
    obtain ⟨f,hf,mid⟩ := w
    exact classify_pooled_route dual (fun x hx g hg => B.core g hg x hx) f hf mid
      (portWitness B dual) _ pay

/-- An optimal local solver automatically meets its target: the strict
real stock proves the price is attainable on this particular topology. -/
theorem optimal_target (T : Block B U fallback) (dual : PinnedDuality B.G) (F : Stock T.graph)
    (opt : Optimal T.graph T.caps F) :
    value F = T.island.constantRow T.site (fun i => (T.caps i : ℝ)) := by
  obtain ⟨S,best,top,_⟩ := T.strict dual
  exact ((best.2 F opt.1).antisymm (opt.2 S best.1)).trans top

end Block

variable (B) (dual : PinnedDuality B.G)
variable (T : (U : Component B.G B.c) → Block B U fallback)

include dual

private theorem transfer {x : Fin B.G.nE → ℝ}
    (F : (U : Component B.G B.c) → Stock (T U).graph)
    (nonneg : ∀ U, ∀ z ∈ F U, 0 ≤ z.2)
    (capacity : ∀ U j, load (F U) j ≤ shareCap B.G B.c (zeroComponent B.G B.c (T U).base)
      (T U).label (pricedSleeve B.c) x j)
    (reaches : ∀ U, (T U).island.constantRow (T U).site
      (shareCap B.G B.c (zeroComponent B.G B.c (T U).base) (T U).label (pricedSleeve B.c) x) ≤ value (F U)) :
    ∃ D : LocalStocks B.G B.c, D.Saturated (pricedSleeve B.c) x ∧
      (∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)) ∧
      ((∀ U, OnGrid 1 (F U)) → ∀ U, OnGrid 1 (D.stock U)) := by
  classical
  have convertOne (U : Component B.G B.c) (t : Block B U fallback) (S : Stock t.graph)
      (nn : ∀ z ∈ S, 0 ≤ z.2)
      (cap : ∀ i, load S i ≤ shareCap B.G B.c (zeroComponent B.G B.c t.base) t.label (pricedSleeve B.c) x i)
      (top : t.island.constantRow t.site
        (shareCap B.G B.c (zeroComponent B.G B.c t.base) t.label (pricedSleeve B.c) x) ≤ value S) :
      ∃ H : Stock (localNetwork B.G U.val t.label), (∀ z ∈ H, 0 ≤ z.2) ∧
        (∀ i, load H i ≤ shareCap B.G B.c U.val t.label (pricedSleeve B.c) x i) ∧
        (∀ i s, physicalStub B.G U.val t.label i = some s →
          load H i = shareCap B.G B.c U.val t.label (pricedSleeve B.c) x i) ∧
        (∀ z ∈ H, 0 < z.2 → SegmentClass B.c (baseVertex_eq U ▸ segmentOf z.1)) ∧
        (OnGrid 1 S → OnGrid 1 H) := by
    obtain ⟨W,hW⟩ := U
    obtain ⟨v,ov,eq,p,q,label,site,shape⟩ := t
    dsimp only at eq
    subst W
    let t : Block B ⟨_,hW⟩ fallback := ⟨v,ov,rfl,p,q,label,site,shape⟩
    obtain ⟨full,cl⟩ := t.paid dual _ S nn cap top
    refine ⟨S,nn,cap,full,fun z mem pos => ?_,id⟩
    exact rebase_class (baseVertex_eq ⟨_,hW⟩) (baseVertex_ordinary _) (segmentOf z.1) (cl z mem pos)
  choose H nn cap full cl grid using fun U => convertOne U (T U) (F U) (nonneg U) (capacity U) (reaches U)
  let D : LocalStocks B.G B.c := ⟨fun U => (T U).p,fun U => (T U).q,fun U => (T U).label,H⟩
  refine ⟨D,⟨nn,cap,fun U t => Finset.sum_congr rfl (fun i hi => full U i t (Finset.mem_filter.mp hi).2)⟩,
    ?_,fun all U => grid U (all U)⟩
  rintro ⟨U,i⟩ pos
  apply cl U ((H U).get i) (List.get_mem _ _)
  change 0 < ((H U).get i).2 / 2 at pos
  linarith

/-- Every simultaneously routable share profile is realized by original
paths, with one coordinate for each physical cut edge. -/
theorem real_stock (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (routes : ∀ U, let t := T U
      let C := shareCap B.G B.c (zeroComponent B.G B.c t.base) t.label (pricedSleeve B.c) x
      Reaches t.graph C (t.island.constantRow t.site C)) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e := by
  choose H nn cap top using routes
  obtain ⟨D,sat,cl,_⟩ := transfer B dual T H nn cap top
  exact from_real B dual D cl nd x sat

end BalancedCut

variable {n m : ℕ} (B : Instance n m)

inductive Layout (v : Fin B.G.nV) (fallback : Terminal n m) :
    {p q : ℕ} → (Fin B.G.nE → Bool → Terminal p q) → Site p q → Prop where
  | center (h : ∀ f ∈ minimizers B.G B.c, f.val v = .center) :
    Layout v fallback (centerLabel B.c (zeroComponent B.G B.c v) fallback) .center
  | midpoint (a : Fin n) (b : Fin m) (h : ∃ f ∈ minimizers B.G B.c, f.val v = .midpoint a b) :
    Layout v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b)

structure Block (U : Component B.G B.c) (fallback : Terminal n m) where
  base : Fin B.G.nV
  ordinary : Ordinary B.G base
  vertices : U.val = zeroComponent B.G B.c base
  p : ℕ
  q : ℕ
  label : Fin B.G.nE → Bool → Terminal p q
  site : Site p q
  shape : Layout B base fallback label site

variable {B}
variable {U : Component B.G B.c} {fallback : Terminal n m}
namespace Block

noncomputable abbrev graph (T : Block B U fallback) := localNetwork B.G (zeroComponent B.G B.c T.base) T.label
noncomputable abbrev caps (T : Block B U fallback) := localCap B.G B.c (zeroComponent B.G B.c T.base) T.label
noncomputable abbrev island (T : Block B U fallback) := zeroComponentIsland B.G B.c T.base T.ordinary T.label

private theorem balancedLayout {v p q label site}
    (shape : @Layout n m B v fallback p q label site) :
    BalancedCut.Layout B.balanced v fallback label site := by
  cases shape with
  | center h => exact .center h
  | midpoint a b h => exact .midpoint a b h

/-- The same physical labels and base vertex carry over to the single-stock cut. -/
def toBalanced (T : Block B U fallback) : BalancedCut.Block B.balanced U fallback where
  base := T.base
  ordinary := T.ordinary
  vertices := T.vertices
  p := T.p
  q := T.q
  label := T.label
  site := T.site
  shape := balancedLayout T.shape

theorem exists_layout (U : Component B.G B.c) (fallback : Terminal n m) : Nonempty (Block B U fallback) := by
  obtain ⟨v,ord,verts⟩ := U.property
  by_cases h : ∀ f ∈ minimizers B.G B.c, f.val v = .center
  · exact ⟨⟨v,ord,verts,_,_,_,_,.center h⟩⟩
  · push_neg at h
    obtain ⟨f,hf,off⟩ := h
    have core := B.core f hf v ord
    generalize site : f.val v = s at core off
    cases core with
    | center => exact (off rfl).elim
    | midpoint a d => exact ⟨⟨v,ord,verts,2,2,_,_,.midpoint a d ⟨f,hf,site⟩⟩⟩

theorem strict (T : Block B U fallback) (dual : PinnedDuality B.G) :
    StrictLocalOptimum B.c T.base T.ordinary T.label T.site :=
  T.toBalanced.strict dual

/-- For a real solver at any share vector, a feasible flow meeting the
price target saturates all stubs and classifies each positive occurrence. -/
theorem paid (T : Block B U fallback) (dual : PinnedDuality B.G) (C : Fin T.graph.nE → ℝ)
    (F : Stock T.graph) (nn : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ i, load F i ≤ C i)
    (top : T.island.constantRow T.site C ≤ value F) :
    (∀ i t, T.island.stub i = some t → load F i = C i) ∧
      ∀ z ∈ F, 0 < z.2 → SegmentClass B.c (segmentOf z.1) :=
  T.toBalanced.paid dual C F nn cap top

/-- An optimal local solver automatically meets its target: the strict
real stock proves the price is attainable on this particular topology. -/
theorem optimal_target (T : Block B U fallback) (dual : PinnedDuality B.G) (F : Stock T.graph)
    (opt : Optimal T.graph T.caps F) :
    value F = T.island.constantRow T.site (fun i => (T.caps i : ℝ)) :=
  T.toBalanced.optimal_target dual F opt

end Block

variable (B) (dual : PinnedDuality B.G)
variable (T : (U : Component B.G B.c) → Block B U fallback)

include dual

private theorem transfer {x : Fin B.G.nE → ℝ}
    (F : (U : Component B.G B.c) → Stock (T U).graph)
    (nonneg : ∀ U, ∀ z ∈ F U, 0 ≤ z.2)
    (capacity : ∀ U j, load (F U) j ≤ shareCap B.G B.c (zeroComponent B.G B.c (T U).base)
      (T U).label (pricedSleeve B.c) x j)
    (reaches : ∀ U, (T U).island.constantRow (T U).site
      (shareCap B.G B.c (zeroComponent B.G B.c (T U).base) (T U).label (pricedSleeve B.c) x) ≤ value (F U)) :
    ∃ D : LocalStocks B.G B.c, D.Saturated (pricedSleeve B.c) x ∧
      (∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)) ∧
      ((∀ U, OnGrid 1 (F U)) → ∀ U, OnGrid 1 (D.stock U)) :=
  BalancedCut.transfer B.balanced dual (fun U => (T U).toBalanced) F nonneg capacity reaches

/-- Local copies and classified physical endpoints, before any parent path is produced. -/
structure Packets (B : Instance n m) where
  D : LocalStocks B.G B.c
  classes : ∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)
  atoms : D.Atomic
  sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)

variable (F : (U : Component B.G B.c) → Stock (T U).graph)
  (best : ∀ U, Optimal (T U).graph (T U).caps (F U))
  (grid : ∀ U, OnGrid 1 (F U))

/-- Convert the given integral local solutions into unit records. Only
local reindexings and route copies are chosen; all parent paths are
subsequently formed by sewing those records. -/
noncomputable def packets : Packets B := by
  have caps (U : Component B.G B.c) :
      shareCap B.G B.c (zeroComponent B.G B.c (T U).base) (T U).label (pricedSleeve B.c)
        (fun _ => (1/2 : ℝ)) = fun i => ((T U).caps i : ℝ) :=
    funext (shareCap_half _ _ _ _ _)
  let a := transfer B dual T (x := fun _ => 1/2) F (fun U => (best U).1.1)
    (fun U i => by rw [caps]; exact (best U).1.2 i)
    (fun U => by rw [caps]; exact ((T U).optimal_target dual _ (best U)).ge)
  let localStocks := a.choose
  let copy := localStocks.atomize (a.choose_spec.2.2 grid) a.choose_spec.1 a.choose_spec.2.1
  exact ⟨copy.choose,fun i _ => copy.choose_spec.2.2 i,copy.choose_spec.1,copy.choose_spec.2.1⟩

noncomputable def assemble : Stock B.G :=
  let p := packets B dual T F best grid
  sew B dual p.D p.classes p.atoms p.sat

/-- Solving each local labeled small-part problem and supplying its integral
optimal paths suffices. Classifications, saturation, and physical matching
are supplied by the frozen sweep. -/
theorem assemble_correct (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (assemble B dual T F best grid) ∧ OnGrid 2 (assemble B dual T F best grid) :=
  let p := packets B dual T F best grid
  sew_correct B dual p.D p.classes p.atoms p.sat nd

/-- Every simultaneously routable share profile is realized by original
paths, with one coordinate for each physical cut edge. -/
theorem real_stock (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (routes : ∀ U, let t := T U
      let C := shareCap B.G B.c (zeroComponent B.G B.c t.base) t.label (pricedSleeve B.c) x
      Reaches t.graph C (t.island.constantRow t.site C)) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e :=
  B.balanced.real_stock dual (fun U => (T U).toBalanced) nd x routes

/-- The admissible real share profiles of these actual block networks
have only the half point on the cut. -/
theorem rigid (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (routes : ∀ U, let t := T U
      let C := shareCap B.G B.c (zeroComponent B.G B.c t.base) t.label (pricedSleeve B.c) x
      Reaches t.graph C (t.island.constantRow t.site C)) : ∀ e ∈ B.cut, x e = 1/2 := by
  choose F nn cap top using routes
  obtain ⟨D,sat,cl,_⟩ := transfer B dual T F nn cap top
  exact real_rigid B dual D cl nd x sat

end Multiflow.DoubleClique.Island.Frozen
