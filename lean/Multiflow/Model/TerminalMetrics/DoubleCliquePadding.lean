import Multiflow.Model.Networks.DoubleCliqueModel

/-! Padding a supply network by isolated terminals preserves the physical path
LP in both directions. All original edge identifiers and capacities are kept.
The same transport handles exchange of the two terminal parts. -/

namespace Multiflow.DoubleClique

variable {n m p q : ℕ} {G : Network n m}

structure Padding (G : Network n m) (p q : ℕ) where
  size : ℕ
  vertex : Fin G.nV ↪ Fin size
  tag : Terminal n m ↪ Terminal p q
  site : Terminal p q ↪ Fin size
  commute : ∀ t, site (tag t) = vertex (G.terminal t)
  oldSite : ∀ t v, site t = vertex v → ∃ s, t = tag s
  metric : ∀ s t, dist (tag s) (tag t) = dist s t

namespace Padding

variable (D : Padding G p q)

def network : Network p q where
  nV := D.size
  nE := G.nE
  edge e := (D.vertex (G.edge e).1, D.vertex (G.edge e).2)
  terminal := D.site
  terminal_injective := D.site.injective

def step (a : Fin G.nE × Fin G.nV) : Fin G.nE × Fin D.size :=
  (a.1, D.vertex a.2)

private theorem joins_iff (e : Fin G.nE) (u v : Fin G.nV) :
    D.network.Joins e (D.vertex u) (D.vertex v) ↔ G.Joins e u v := by
  simp [Network.Joins, network, Prod.ext_iff]

private theorem walk_map (u v : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :
    D.network.WalksTo (D.vertex u) (xs.map D.step) (D.vertex v) ↔ G.WalksTo u xs v := by
  induction xs generalizing u with
  | nil => exact D.vertex.injective.eq_iff
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    simp only [List.map_cons, step, Network.WalksTo, D.joins_iff, ih]

private theorem dropLast_image {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).dropLast = xs.dropLast.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys => exact congrArg (List.cons (f a)) ih

private theorem verts (xs : List (Fin G.nE × Fin G.nV)) :
    (xs.map D.step).map Prod.snd = (xs.map Prod.snd).map D.vertex := by
  simp [List.map_map, Function.comp_def, step]

def route (r : Route G) : Route D.network where
  src := D.tag r.src
  dst := D.tag r.dst
  distinct := fun h => r.distinct (D.tag.injective h)
  steps := r.steps.map D.step
  walksTo := by
    change D.network.WalksTo (D.site (D.tag r.src)) _ (D.site (D.tag r.dst))
    rw [D.commute, D.commute]
    exact (D.walk_map _ _ _).2 r.walksTo
  simple := by
    change (D.site (D.tag r.src) :: _).Nodup
    rw [D.commute]
    erw [D.verts r.steps]
    exact r.simple.map D.vertex.injective
  interior := by
    intro v hv t ht
    erw [D.verts r.steps, dropLast_image] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨s, rfl⟩ := D.oldSite t w ht.symm
    change D.vertex w = D.site (D.tag s) at ht
    rw [D.commute] at ht
    exact r.interior w hw s (D.vertex.injective ht)

/-- A walk starting at an old vertex cannot reach any added vertex. -/
private theorem walk_image (xs : List (Fin G.nE × Fin D.size))
    (u : Fin G.nV) (v : Fin D.size) (h : D.network.WalksTo (D.vertex u) xs v) :
    ∃ (w : Fin G.nV) (ys : List (Fin G.nE × Fin G.nV)), v = D.vertex w ∧ xs = ys.map D.step := by
  induction xs generalizing u with
  | nil => exact ⟨u, [], h.symm, rfl⟩
  | cons a xs ih =>
    rcases a with ⟨e,z⟩
    obtain ⟨hj, ht⟩ := h
    have hz : ∃ w, z = D.vertex w := by
      rcases hj with hj | hj
      · exact ⟨(G.edge e).2, (congrArg Prod.snd hj).symm⟩
      · exact ⟨(G.edge e).1, (congrArg Prod.fst hj).symm⟩
    obtain ⟨u', rfl⟩ := hz
    obtain ⟨w, ys, hw, hys⟩ := ih u' ht
    exact ⟨w, (e,u') :: ys, hw, by rw [hys]; rfl⟩

theorem route_surjective : Function.Surjective D.route := by
  intro r
  obtain ⟨s,t,hst,xs,hw,hs,hi⟩ := r
  have hsrc : ∃ a, s = D.tag a := by
    cases xs with
    | nil => exact False.elim (hst (D.site.injective hw))
    | cons x xs =>
      rcases x with ⟨e,w⟩
      obtain ⟨hj, _⟩ := hw
      rcases hj with h|h
      · exact D.oldSite s _ (congrArg Prod.fst h).symm
      · exact D.oldSite s _ (congrArg Prod.snd h).symm
  obtain ⟨a, rfl⟩ := hsrc
  change D.network.WalksTo (D.site (D.tag a)) xs (D.site t) at hw
  rw [D.commute] at hw
  obtain ⟨w, ys, he, hx⟩ := D.walk_image xs _ _ hw
  obtain ⟨b, rfl⟩ := D.oldSite t w he
  subst xs
  rw [D.commute] at hw
  have hwalk := (D.walk_map _ _ _).1 hw
  change (D.site (D.tag a) :: _).Nodup at hs
  rw [D.commute] at hs
  erw [D.verts ys] at hs
  have hsimple : (G.terminal a :: ys.map Prod.snd).Nodup :=
    List.Nodup.of_map D.vertex hs
  have hinner : ∀ v ∈ (ys.map Prod.snd).dropLast, ∀ s, v ≠ G.terminal s := by
    intro v hv s h
    apply hi (D.vertex v) _ (D.tag s)
    · change D.vertex v = D.site (D.tag s)
      rw [D.commute, h]
    · erw [D.verts ys, dropLast_image]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
  refine ⟨⟨a,b,fun h => hst (congrArg D.tag h),ys,hwalk,hsimple,hinner⟩, rfl⟩

def stock (F : Stock G) : Stock D.network := F.map fun a => (D.route a.1, a.2)

private theorem stock_surjective : Function.Surjective D.stock := by
  intro H
  induction H with
  | nil => exact ⟨[], rfl⟩
  | cons a H ih =>
    obtain ⟨r,w⟩ := a
    obtain ⟨s, rfl⟩ := D.route_surjective r
    obtain ⟨F, rfl⟩ := ih
    exact ⟨(s,w) :: F, rfl⟩

private theorem uses (r : Route G) (e : Fin G.nE) : (D.route r).uses e = r.uses e := by
  simp [Route.uses, route, step, List.map_map, Function.comp_def]

private theorem loads (F : Stock G) (e : Fin G.nE) : load (D.stock F) e = load F e := by
  simp [load, stock, List.map_map, Function.comp_def, D.uses]

theorem values (F : Stock G) : value (D.stock F) = value F := by
  simp [value, stock, List.map_map, Function.comp_def, route, D.metric]

theorem feasible (c : Fin G.nE → ℕ) (F : Stock G) :
    Feasible D.network c (D.stock F) ↔ Feasible G c F := by
  constructor
  · intro h
    exact ⟨fun a ha => h.1 (D.route a.1, a.2) (List.mem_map.mpr ⟨a, ha, rfl⟩),
      fun e => by simpa only [D.loads] using h.2 e⟩
  · intro h
    refine ⟨?_, fun e => by simpa only [D.loads] using h.2 e⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact h.1 a ha

private theorem grid (k : ℕ) (F : Stock G) : OnGrid k (D.stock F) ↔ OnGrid k F := by
  constructor
  · intro h a ha
    exact h (D.route a.1,a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact h a ha

theorem gridOpt_iff (c : Fin G.nE → ℕ) (k : ℕ) :
    GridOpt D.network c k ↔ GridOpt G c k := by
  constructor
  · rintro ⟨H, hf, hg⟩
    obtain ⟨F, rfl⟩ := D.stock_surjective H
    refine ⟨F, ⟨(D.feasible c F).1 hf.1, ?_⟩, (D.grid k F).1 hg⟩
    intro S hs
    simpa only [D.values] using hf.2 (D.stock S) ((D.feasible c S).2 hs)
  · rintro ⟨F, hf, hg⟩
    refine ⟨D.stock F, ⟨(D.feasible c F).2 hf.1, ?_⟩, (D.grid k F).2 hg⟩
    intro H hh
    obtain ⟨S, rfl⟩ := D.stock_surjective H
    simpa only [D.values] using hf.2 S ((D.feasible c S).1 hh)

theorem innerEuler (c : Fin G.nE → ℕ) (h : InnerEuler G c) : InnerEuler D.network c := by
  intro v hnon
  by_cases hv : ∃ u, v = D.vertex u
  · obtain ⟨u,rfl⟩ := hv
    have he := h u (by
      intro t ht
      apply hnon (D.tag t)
      change D.vertex u = D.site (D.tag t)
      rw [D.commute, ht])
    simpa [degree, network] using he
  · have hne : ∀ u, D.vertex u ≠ v := fun u hu => hv ⟨u,hu.symm⟩
    simp [degree, network, hne]

end Padding

private def addTag : Terminal n m → Terminal (n+1) m
  | .inl i => .inl i.succ
  | .inr i => .inr i

private def added : Terminal (n+1) m := .inl 0

private theorem tagCases (t : Terminal (n+1) m) :
    t = added ∨ ∃ s, t = addTag s := by
  cases t with
  | inr i => exact Or.inr ⟨.inr i, rfl⟩
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨.inl j, rfl⟩

private def addSite (G : Network n m) : Terminal (n+1) m → Fin (G.nV+1)
  | .inl i => Fin.cases 0 (fun j => (G.terminal (.inl j)).succ) i
  | .inr j => (G.terminal (.inr j)).succ

private theorem addSite_tag (G : Network n m) (s : Terminal n m) :
    addSite G (addTag s) = (G.terminal s).succ := by cases s <;> rfl

private theorem addSite_added (G : Network n m) : addSite G added = 0 := rfl

/-- Adjoin one isolated terminal in the first part. -/
def addLeft (G : Network n m) : Padding G (n+1) m where
  size := G.nV+1
  vertex := ⟨Fin.succ, Fin.succ_injective _⟩
  tag := ⟨addTag, by intro s t h; cases s <;> cases t <;> simp_all [addTag]⟩
  site := ⟨addSite G, by
    intro a b h
    rcases tagCases a with rfl | ⟨s,rfl⟩ <;> rcases tagCases b with rfl | ⟨t,rfl⟩
    · rfl
    · rw [addSite_added, addSite_tag] at h
      exact False.elim ((G.terminal t).succ_ne_zero h.symm)
    · simp [addSite_added, addSite_tag] at h
    · rw [addSite_tag, addSite_tag] at h
      exact congrArg addTag (G.terminal_injective (Fin.succ_injective _ h))⟩
  commute := addSite_tag G
  oldSite := by
    intro t v h
    rcases tagCases t with rfl | ht
    · change addSite G added = v.succ at h
      rw [addSite_added] at h
      exact False.elim (v.succ_ne_zero h.symm)
    · exact ht
  metric := by intro s t; cases s <;> cases t <;> simp [addTag,dist]

/-- Reverse the names of the two parts without changing the graph. -/
def swapParts (G : Network n m) : Padding G m n where
  size := G.nV
  vertex := ⟨id, fun _ _ h => h⟩
  tag := ⟨Sum.swap, by intro s t h; simpa using congrArg Sum.swap h⟩
  site := ⟨fun s => G.terminal s.swap, by
    intro s t h
    simpa using congrArg Sum.swap (G.terminal_injective h)⟩
  commute := by intro t; simp
  oldSite := by intro t _ _; exact ⟨t.swap, by simp⟩
  metric := by intro s t; cases s <;> cases t <;> rfl

theorem eulerBound_of_addLeft {k : ℕ} (h : EulerBound (n+1) m k) : EulerBound n m k := by
  intro G c he
  exact ((addLeft G).gridOpt_iff c k).1 (h (addLeft G).network c ((addLeft G).innerEuler c he))

theorem generalBound_of_addLeft {k : ℕ} (h : GeneralBound (n+1) m k) :
    GeneralBound n m k := by
  intro G c
  exact ((addLeft G).gridOpt_iff c k).1 (h (addLeft G).network c)

theorem eulerBound_swap {k : ℕ} (h : EulerBound m n k) : EulerBound n m k := by
  intro G c he
  exact ((swapParts G).gridOpt_iff c k).1 (h (swapParts G).network c ((swapParts G).innerEuler c he))

theorem generalBound_swap {k : ℕ} (h : GeneralBound m n k) : GeneralBound n m k := by
  intro G c
  exact ((swapParts G).gridOpt_iff c k).1 (h (swapParts G).network c)

/-- Exactly the published two-sided input is needed here. A singleton is
embedded with an isolated new terminal; symmetry deals with either order. -/
theorem small_eulerBound_of_two (KM : ∀ r, 1 ≤ r → EulerBound 2 r 1)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : min n m ≤ 2) : EulerBound n m 1 := by
  have row (a b : ℕ) (ha : 1 ≤ a) (hta : a ≤ 2) (hb : 1 ≤ b) : EulerBound a b 1 := by
    obtain h | h : a = 1 ∨ a = 2 := by omega
    · subst a
      exact eulerBound_of_addLeft (KM b hb)
    · subst a
      exact KM b hb
  by_cases h : n ≤ 2
  · exact row n m hn h hm
  · apply eulerBound_swap
    exact row m n hm (by omega) hn

end Multiflow.DoubleClique
