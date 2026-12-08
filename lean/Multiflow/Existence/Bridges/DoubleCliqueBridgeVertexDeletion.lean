import Multiflow.Existence.Bridges.DoubleCliqueBridgeElimination
import Multiflow.Existence.Bridges.DoubleCliqueBridgeRootInterval
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic

/-! In a connected subcubic ordinary graph with no bridge, deleting
one ordinary vertex leaves all other ordinary vertices connected by
actual physical walks avoiding every edge incident to the deleted site. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private transfer from Multiflow.Existence.Bridges.DoubleCliqueBridgeRootInterval
open private append_walk from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
variable {n m : ℕ} {G : Network n m}

private def crosses (G : Network n m) (d : Fin G.nV → Bool) : Finset (Fin G.nE) :=
  Finset.univ.filter (fun j => IsOrdinaryEdge G j ∧ d (G.edge j).1≠d (G.edge j).2)

private theorem two_crossings (noBridge : ∀ (e : Fin G.nE), IsOrdinaryEdge G e →
    ∀ d : Fin G.nV → Bool, d (G.edge e).1 ≠ d (G.edge e).2 →
      (∀ j, j≠e → IsOrdinaryEdge G j → d (G.edge j).1=d (G.edge j).2) → False)
    {a b : Fin G.nV} (d : Fin G.nV → Bool) (across : d a≠d b)
    (xs : PhysicalSteps G) (walk : G.WalksTo a xs b) (good : ∀ j∈xs.map Prod.fst, IsOrdinaryEdge G j) :
    2 ≤ (crosses G d).card := by
  classical
  have nonempty : (crosses G d).Nonempty := by
    by_contra! no
    apply across
    apply transfer (fun x => d a=d x) xs walk rfl
    intro e he u v edge h
    have same : d (G.edge e).1=d (G.edge e).2 := by
      by_contra diff
      have mem : e∈crosses G d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,good _ he,diff⟩
      exact no ⟨e,mem⟩
    apply h.trans
    rcases edge with eq|eq
    · simpa only [eq] using same
    · simpa only [eq] using same.symm
  by_cases big : 2 ≤ (crosses G d).card
  · exact big
  have one : (crosses G d).card=1 := by have := Finset.card_pos.mpr nonempty; omega
  obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one
  exfalso
  have he : e∈crosses G d := eq ▸ Finset.mem_singleton_self _
  obtain ⟨oe,split⟩ := (Finset.mem_filter.mp he).2
  apply noBridge e oe d split
  intro j ne oj
  by_contra hit
  have mem : j∈crosses G d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,oj,hit⟩
  exact ne (Finset.mem_singleton.mp (eq ▸ mem))

theorem ordinary_walk_after_deletion (noBridge : ∀ (e : Fin G.nE), IsOrdinaryEdge G e →
    ∀ d : Fin G.nV → Bool, d (G.edge e).1 ≠ d (G.edge e).2 →
      (∀ j, j≠e → IsOrdinaryEdge G j → d (G.edge j).1=d (G.edge j).2) → False)
    (v x y : Fin G.nV) (small : (ordinaryEdgesAt G v).card≤3) (xv : x≠v) (yv : y≠v)
    (path : ∃xs : PhysicalSteps G, G.WalksTo x xs y ∧ ∀j∈xs.map Prod.fst, IsOrdinaryEdge G j) :
    ∃xs : PhysicalSteps G, G.WalksTo x xs y ∧ ∀j∈xs.map Prod.fst,
      IsOrdinaryEdge G j ∧ (G.edge j).1≠v ∧ (G.edge j).2≠v := by
  classical
  let safe (j : Fin G.nE) := IsOrdinaryEdge G j ∧ (G.edge j).1≠v ∧ (G.edge j).2≠v
  let R (z : Fin G.nV) := z≠v ∧ ∃xs : PhysicalSteps G, G.WalksTo x xs z ∧ ∀j∈xs.map Prod.fst, safe j
  have rx : R x := ⟨xv,[],rfl,by simp⟩
  suffices R y from this.2
  by_contra ry
  let L (z : Fin G.nV) := decide (R z)
  let T (z : Fin G.nV) := decide (z≠v ∧ ¬R z)
  have rv : ¬R v := fun h => h.1 rfl
  have append {u w : Fin G.nV} (j : Fin G.nE) (join : G.Joins j u w) (sj : safe j) (wv : w≠v) (h : R u) : R w := by
    obtain ⟨_,xs,wk,clean⟩ := h
    refine ⟨wv,xs++[(j,w)],append_walk xs _ wk (show G.WalksTo u [(j,w)] w from ⟨join,rfl⟩),?_⟩
    intro k hk
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with old|rfl
    · exact clean _ old
    · exact sj
  have stable (j : Fin G.nE) (sj : safe j) : R (G.edge j).1 ↔ R (G.edge j).2 := by
    have edge : G.Joins j (G.edge j).1 (G.edge j).2 := Or.inl (Prod.eta _).symm
    exact ⟨append j edge sj sj.2.2,append j edge.symm sj sj.2.1⟩
  obtain ⟨xs,walk,good⟩ := path
  have lc := two_crossings noBridge L (show L x≠L y by simp [L,rx,ry]) xs walk good
  have tc := two_crossings noBridge T (show T x≠T y by simp [T,rx,ry,yv]) xs walk good
  have inside (j) (oj : IsOrdinaryEdge G j) (away : (G.edge j).1≠v ∧ (G.edge j).2≠v) :
      L (G.edge j).1=L (G.edge j).2 ∧ T (G.edge j).1=T (G.edge j).2 := by
    have eq := stable j ⟨oj,away⟩
    simp [L,T,eq,away]
  have sub : crosses G L ∪ crosses G T ⊆ ordinaryEdgesAt G v := by
    intro j hj
    rcases Finset.mem_union.mp hj with l|t
    · obtain ⟨oj,diff⟩ := (Finset.mem_filter.mp l).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,oj,?_⟩
      by_contra! away
      exact diff (inside j oj away).1
    · obtain ⟨oj,diff⟩ := (Finset.mem_filter.mp t).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,oj,?_⟩
      by_contra! away
      exact diff (inside j oj away).2
  have dis : Disjoint (crosses G L) (crosses G T) := by
    apply Finset.disjoint_left.mpr
    intro j hl ht
    have atv := (Finset.mem_filter.mp (sub (Finset.mem_union_left _ hl))).2.2
    have l := (Finset.mem_filter.mp hl).2.2
    have t := (Finset.mem_filter.mp ht).2.2
    rcases atv with u|w
    · by_cases h : R (G.edge j).2 <;> simp_all [L,T]
    · by_cases h : R (G.edge j).1 <;> simp_all [L,T]
  have up := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at up
  omega

/-- Every two surviving ordinary vertices remain joined after deletion of
all physical edges incident to the designated ordinary vertex. -/
theorem CenterCase.ordinary_connected_without (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (hn : 2≤n) (hm : 2≤m) (v x y : Fin B.G.nV) (ov : CutParity.Ordinary B.G v)
    (ox : CutParity.Ordinary B.G x) (oy : CutParity.Ordinary B.G y) (xv : x≠v) (yv : y≠v) :
    ∃xs : PhysicalSteps B.G, B.G.WalksTo x xs y ∧ ∀j∈xs.map Prod.fst,
      IsOrdinaryEdge B.G j ∧ (B.G.edge j).1≠v ∧ (B.G.edge j).2≠v := by
  let t : Terminal n m := .inl ⟨0,by omega⟩
  obtain ⟨xs,walk,ok⟩ := B.conn x y ox oy
  apply ordinary_walk_after_deletion (fun e oe d split closed =>
    B.no_ordinary_bridge dual red blue hn hm e ⟨oe,d,split,closed⟩) v x y
    (B.subcubic_at dual t v ov).2.1 xv yv
  exact ⟨xs,walk,fun j hj => (ok j hj).2⟩

/-- Any assignment constant across the exterior ordinary edges takes a
single value on the complete ordinary exterior of a deleted site. -/
theorem CenterCase.exterior_constant (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (hn : 2≤n) (hm : 2≤m) (v : Fin B.G.nV) (ov : CutParity.Ordinary B.G v)
    {α : Type*} (label : Fin B.G.nV → α)
    (flat : ∀j, IsOrdinaryEdge B.G j → (B.G.edge j).1≠v → (B.G.edge j).2≠v →
      label (B.G.edge j).1=label (B.G.edge j).2)
    (x y : Fin B.G.nV) (ox : CutParity.Ordinary B.G x) (oy : CutParity.Ordinary B.G y) (xv : x≠v) (yv : y≠v) :
    label x=label y := by
  obtain ⟨xs,walk,ok⟩ := B.ordinary_connected_without dual red blue hn hm v x y ov ox oy xv yv
  apply transfer (fun z => label x=label z) xs walk rfl
  intro j hj a b edge eq
  obtain ⟨oj,one,two⟩ := ok j hj
  have equal := flat j oj one two
  apply eq.trans
  rcases edge with h|h
  · simpa only [h] using equal
  · simpa only [h] using equal.symm

/-- With center held at one endpoint, two different natural roots of one
color cannot both furnish ceiling-price witnesses at the other endpoint
when the physical edge between them is deleted. -/
theorem CenterCase.no_two_center_gate_roots (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (hn : 2≤n) (hm : 2≤m) (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e)
    (v w : Fin B.G.nV) (join : B.G.Joins e v w) (s t : Terminal n m) (far : dist s t=2)
    (f g : Pinned B.G) (fc : f.val v=.center) (gc : g.val v=.center) (fs : f.val w=natural s) (gt : g.val w=natural t)
    (ft : pinnedCost (fun j => if j=e then 0 else B.c j) f=terminalCeiling B.G B.c)
    (gtight : pinnedCost (fun j => if j=e then 0 else B.c j) g=terminalCeiling B.G B.c) : False := by
  obtain ⟨d,across,closed⟩ := (B.two_gate_separator (dual _) e v w join s t far f g fc gc fs gt ft gtight).1
  apply B.no_ordinary_bridge dual red blue hn hm e ⟨oe,d,?_,closed⟩
  rcases join with eq|eq
  · simpa only [eq] using across
  · simpa only [eq] using across.symm

end
end Multiflow.DoubleClique.Island
