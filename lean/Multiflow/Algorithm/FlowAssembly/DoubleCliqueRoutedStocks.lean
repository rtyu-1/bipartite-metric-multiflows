import Multiflow.Existence.InternalEdges.DoubleCliqueComponentActive
import Multiflow.Center.Matchings.DoubleCliquePhysicalEventRoles
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryOccurrence

/-! Real sleeve profiles passing the simultaneous component tests give a
single family of actual classified local stocks and a matching of all
individual physical sleeve ends. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open scoped Classical

open Island Island.PortGeometry Island.SignedRows LocalStocks
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
variable {n m p q : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

private theorem full_at_real_core {H : Network p q} (J : LocalIsland H) (s : Site p q)
    (hs : CoreSite s) (C : Fin H.nE → ℝ) (F : Stock H) (nn : ∀ a ∈ F, 0 ≤ a.2)
    (cap : ∀ i, load F i ≤ C i) (top : J.constantRow s C ≤ value F)
    {i t} (stub : J.stub i = some t) : load F i = C i := by
  obtain ⟨f,row⟩ := J.constant_row_realized s
  have adm := pinned_admissible f.val f.property
  have eq := (realWeakDuality _ adm F nn C cap).antisymm ((row C).trans_le top)
  rcases (cap i).eq_or_lt with done | less
  · exact done
  have zero := zero_price_of_slack _ adm F nn C cap eq less
  have price := row (fun j => if j = i then (1 : ℝ) else 0)
  simp only [LocalIsland.constantRow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,stub] at price
  have ne : natural t ≠ s := by cases hs <;> cases t <;> simp [natural]
  have pos : 0 < (siteDist (natural t) s : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (fun h => ne ((siteDist_eq_zero _ _).mp h)))
  exact ((div_pos pos (by norm_num : (0 : ℝ) < 2)).ne' (price.symm.trans zero)).elim

private theorem cast_pred {U V : Finset (Fin G.nV)} (eq : U = V) (P : Segment G U)
    (test : ∀ W, Segment G W → Prop) (h : test _ P) : test _ (eq ▸ P) := by
  subst V
  exact h

private theorem rebase_class {u v : Fin G.nV}
    (eq : zeroComponent G c u = zeroComponent G c v) (ov : Ordinary G v)
    (P : Segment G (zeroComponent G c u)) (h : SegmentClass c P) :
    SegmentClass c (eq ▸ P : Segment G (zeroComponent G c v)) := by
  have change (t : ∀ W, Segment G W → Prop) := cast_pred eq P t
  cases h with
  | bank flip b s x y z l r =>
    exact .bank flip b s (change (fun _ Q => (Q.orient flip).first.blue = b) x)
      (change (fun _ Q => (Q.orient flip).last.blue = b) y) z
      (change (fun _ Q => (Q.orient flip).first.role c b = some (.away s)) l)
      (change (fun _ Q => (Q.orient flip).last.role c b = some (.toward s)) r)
  | neutral b s t x y p q ne l r =>
    exact .neutral b s t (change (fun _ Q => Q.first.blue = b) x)
      (change (fun _ Q => Q.last.blue = b) y) p q ne
      (change (fun _ Q => Q.first.role c b = some (.neutral s)) l)
      (change (fun _ Q => Q.last.role c b = some (.neutral t)) r)
  | cross a d pure neq left right =>
    have hv : v ∈ zeroComponent G c u := eq.symm ▸ zeroComponent_self G c ov
    exact .cross a d (fun f hf => (zeroComponent_constant G c hv f hf).symm.trans (pure f hf))
      (change (fun _ Q => Q.first.blue ≠ Q.last.blue) neq)
      (change (fun _ Q => Q.first.outside = G.terminal (owner Q.first.blue a d)) left)
      (change (fun _ Q => Q.last.outside = G.terminal (owner Q.last.blue a d)) right)

variable (B : PricedFailure n m)

def live (e : Fin B.G.nE) : Prop := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
noncomputable def marked (e : Fin B.G.nE) : Bool := by classical exact decide (live B e)
noncomputable def routedShare (x : Sleeve (B : PricedCore n m).toUnitCore → ℝ) : Fin B.G.nE → ℝ := by
  classical exact extendShare (selectEdge (live B)) x

theorem marked_good (e) (h : marked B e = true) : IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e := by
  classical
  have hh : live B e := of_decide_eq_true h
  exact ⟨hh.1,hh.2.1⟩

@[simp] theorem routedShare_at (x : Sleeve (B : PricedCore n m).toUnitCore → ℝ)
    (e : Sleeve (B : PricedCore n m).toUnitCore) : routedShare B x e.val = x e := by
  classical
  simp [routedShare,extendShare,selectEdge,show live B e.val from e.property]

theorem routed_crossings (dual : PinnedDuality B.G) (D : LocalStocks B.G B.c) :
    D.HasCrossings (marked B) := by
  obtain ⟨F,opt⟩ := B.optimum
  intro a
  let u := D.port a.val
  obtain ⟨ordinary,positive⟩ := marked_good B u.edge a.property
  have halves := B.halves F opt u.edge ordinary positive
  have traffic : 0 < tagColorLoad F u.edge (fun r => terminalBlue r.src) u.blue := by
    cases h : u.blue <;> simp [halves.1,halves.2]
  exact sleeve_crossing_of_load B.c dual (IsOrdinaryEdge B.G)
    (fun f hf e h => ⟨B.core f hf _ h.1,B.core f hf _ h.2⟩)
    opt ordinary positive u.joins traffic

private theorem all_paid {x : Fin B.G.nV} (ord : Ordinary B.G x) {fallback : Terminal n m}
    {p q : ℕ} {label : Fin B.G.nE → Bool → Terminal p q} {s : Site p q} (choice : ChosenSite (B : PricedCore n m) x fallback label s)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H) :
    CoreSite s ∧ ∀ C (F : Stock (localNetwork B.G (zeroComponent B.G B.c x) label)),
      (∀ z ∈ F, 0 ≤ z.2) → (∀ j, load F j ≤ C j) →
      (zeroComponentIsland B.G B.c x ord label).constantRow s C ≤ value F →
      ∀ z ∈ F, 0 < z.2 → SegmentClass B.c (segmentOf z.1) := by
  have positive (e) : 0 < B.c e := by rw [B.one]; decide
  have core := fun v hv f hf => B.core f hf v hv
  cases choice with
  | center h =>
    exact ⟨.center,fun C F nn cap top z hz pos => obstruction_center_occurrence
      B.toNormalizedObstruction (by decide) hn hm dual positive core x ord fallback h C F nn cap top hz pos⟩
  | midpoint a d h =>
    obtain ⟨f,hf,mid⟩ := h
    refine ⟨?_,fun C F nn cap top z hz pos => obstruction_pooled_occurrence
      B.toNormalizedObstruction (by decide) hn hm dual positive core x ord f hf a d mid C F nn cap top hz pos⟩
    unfold pooledSite
    split
    · exact .midpoint 0 0
    · exact .center

private theorem stock_on_component (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {fallback : Terminal n m} (U : Component B.G B.c) (T : ComponentTest (B : PricedCore n m) U fallback)
    (x : Sleeve (B : PricedCore n m).toUnitCore → ℝ) (hr : T.network.routes x) :
    ∃ S : Stock (localNetwork B.G U.val T.label), (∀ z ∈ S, 0 ≤ z.2) ∧
      (∀ j, load S j ≤ shareCap B.G B.c U.val T.label (marked B) (routedShare B x) j) ∧
      (∀ j t, physicalStub B.G U.val T.label j = some t →
        load S j = shareCap B.G B.c U.val T.label (marked B) (routedShare B x) j) ∧
      ∀ z ∈ S, 0 < z.2 → SegmentClass B.c (baseVertex_eq U ▸ segmentOf z.1) := by
  classical
  obtain ⟨s,hs⟩ := U
  obtain ⟨v,ov,eq,p,q,label,site,choice,strict,tags⟩ := T
  dsimp only at eq
  subst s
  let V := zeroComponent B.G B.c v
  let C := shareCap B.G B.c V label (marked B) (routedShare B x)
  let P := fun e => IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  have mask : (fun e => decide (P e)) = marked B := by
    funext e
    by_cases h : P e <;> simp [marked,live,P] at h ⊢
  have coords : extendShare (selectEdge P) x = routedShare B x := by
    funext e
    by_cases h : P e <;> simp [routedShare,extendShare,selectEdge,h,show live B e ↔ P e from Iff.rfl]
  unfold ComponentTest.network at hr
  rw [cutTest_routes] at hr
  have route : Reaches (localNetwork B.G V label) C
      ((zeroComponentIsland B.G B.c v ov label).constantRow site C) := by
    dsimp only at hr
    simpa only [C,← mask,← coords] using hr
  obtain ⟨F,nn,cap,price⟩ := route
  have ⟨hs',cl⟩ := all_paid B ov choice hn hm dual
  refine ⟨F,nn,cap,fun j t hj => full_at_real_core _ site hs' C F nn cap price hj,?_⟩
  intro z hz pos
  apply rebase_class (baseVertex_eq ⟨V,hs⟩) _ (segmentOf z.1) (cl C F nn cap price z hz pos)
  exact baseVertex_ordinary _

/-- From the simultaneous route tests, choose one physical stock in each
component. The same choices saturate every sleeve copy and classify every
positive record in the canonical component used for sewing. -/
theorem routed_stocks (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {fallback : Terminal n m} (T : (U : Component B.G B.c) → ComponentTest (B : PricedCore n m) U fallback)
    (x : Sleeve (B : PricedCore n m).toUnitCore → ℝ) (routes : ∀ U, (T U).network.routes x) :
    ∃ D : LocalStocks B.G B.c, D.Saturated (marked B) (routedShare B x) ∧
      (∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)) ∧
      Nonempty (D.SleeveMatching (marked B) (routedShare B x) (marked_good B)) := by
  classical
  choose F nn cap full cl using fun U => stock_on_component B hn hm dual U (T U) x (routes U)
  let D : LocalStocks B.G B.c := ⟨fun U => (T U).p,fun U => (T U).q,fun U => (T U).label,F⟩
  have sat : D.Saturated (marked B) (routedShare B x) := by
    refine ⟨nn,cap,fun U t => Finset.sum_congr rfl (fun j hj => ?_)⟩
    exact full U j t (Finset.mem_filter.mp hj).2
  refine ⟨D,sat,?_,⟨D.matchAll _ _ (marked_good B) sat⟩⟩
  rintro ⟨U,i⟩ pos
  have hz := cl U ((F U).get i) (List.get_mem _ _)
  apply hz
  change 0 < ((F U).get i).2 / 2 at pos
  linarith

/-- For explicit integral component optima, retain their path weights when
moving the routes to the canonical component representatives. Hence both
the classification and the exact half-share matching hold for integral
local stocks, and their original record masses are half-integral. -/
theorem integral_routed_stocks (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {fallback : Terminal n m} (T : (U : Component B.G B.c) → ComponentTest (B : PricedCore n m) U fallback)
    (F : (U : Component B.G B.c) → Stock (T U).network.graph)
    (data : ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      Optimal t.network.graph d (F U) ∧ OnGrid 1 (F U) ∧ value (F U) = J.constantRow t.site (fun e => (d e : ℝ)) ∧
        ∀ e s, J.stub e = some s → load (F U) e = (d e : ℝ)) :
    ∃ D : LocalStocks B.G B.c, (∀ U, OnGrid 1 (D.stock U)) ∧
      D.Saturated (marked B) (fun _ => 1/2) ∧
      (∀ i : D.Record, 0 < D.recordMass i → SegmentClass B.c (D.islandSegment i)) ∧
      Nonempty (D.SleeveMatching (marked B) (fun _ => 1/2) (marked_good B)) := by
  classical
  have convert_one (U : Component B.G B.c) (t : ComponentTest (B : PricedCore n m) U fallback)
      (S : Stock t.network.graph)
      (info : let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
        let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
        Optimal t.network.graph d S ∧ OnGrid 1 S ∧ value S = J.constantRow t.site (fun e => (d e : ℝ)) ∧
          ∀ e s, J.stub e = some s → load S e = (d e : ℝ)) :
      ∃ H : Stock (localNetwork B.G U.val t.label), OnGrid 1 H ∧
        Feasible _ (localCap B.G B.c U.val t.label) H ∧
        (∀ i s, physicalStub B.G U.val t.label i = some s →
          load H i = ((localCap B.G B.c U.val t.label i : ℕ) : ℝ)) ∧
        ∀ z ∈ H, 0 < z.2 → SegmentClass B.c (baseVertex_eq U ▸ segmentOf z.1) := by
    obtain ⟨W,hW⟩ := U
    obtain ⟨v,ov,eq,p,q,label,site,choice,strict,tags⟩ := t
    dsimp only at eq
    subst W
    obtain ⟨opt,grid,top,full⟩ := info
    have cl := (all_paid B ov choice hn hm dual).2 _ S opt.1.1 opt.1.2 top.ge
    refine ⟨S,grid,opt.1,full,fun z hz pos => ?_⟩
    exact rebase_class (baseVertex_eq ⟨_,hW⟩) (baseVertex_ordinary _) (segmentOf z.1) (cl z hz pos)
  choose H grid feas full cl using fun U => convert_one U (T U) (F U) (data U)
  let D : LocalStocks B.G B.c := ⟨fun U => (T U).p,fun U => (T U).q,fun U => (T U).label,H⟩
  have sat : D.Saturated (marked B) (fun _ => 1/2) := by
    refine ⟨fun U => (feas U).1,?_,?_⟩
    · intro U i
      rw [shareCap_half]
      exact (feas U).2 i
    · intro U s
      apply Finset.sum_congr rfl
      intro i hi
      rw [shareCap_half]
      exact full U i s (Finset.mem_filter.mp hi).2
  refine ⟨D,grid,sat,?_,⟨D.matchAll _ _ (marked_good B) sat⟩⟩
  rintro ⟨U,i⟩ pos
  apply cl U ((H U).get i) (List.get_mem _ _)
  change 0 < ((H U).get i).2 / 2 at pos
  linarith

end Multiflow.DoubleClique.CutParity.Recovery
