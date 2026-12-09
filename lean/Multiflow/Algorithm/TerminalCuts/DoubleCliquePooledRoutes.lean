import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Physical path transport when several terminal labels are identified.
Each edge keeps its original identifier, including parallel boundary arms. -/
namespace Multiflow.DoubleClique.Pooling

variable {n m p q : ℕ} (G : Network n m) (tag : Terminal n m → Terminal p q)

private abbrev V := Fin G.nV ⊕ Terminal p q

private def number : V (p:=p) (q:=q) G ≃ Fin (Fintype.card (V (p:=p) (q:=q) G)) :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp [V,Terminal]))

def site (t : Terminal p q) : Fin (Fintype.card (V (p := p) (q := q) G)) :=
  number G (.inr t)

private def labels := (List.finRange n).map (Sum.inl : Fin n → Terminal n m) ++
  (List.finRange m).map (Sum.inr : Fin m → Terminal n m)

private def terminalAt (v : Fin G.nV) :=
  (labels (n:=n) (m:=m)).find? fun t => decide (G.terminal t = v)

def vertex (v : Fin G.nV) : Fin (Fintype.card (V (p := p) (q := q) G)) :=
  match terminalAt G v with
  | some t => site G (tag t)
  | none => number G (.inl v)

private theorem terminalAt_root (s : Terminal n m) : terminalAt G (G.terminal s) = some s := by
  have mem : s ∈ labels (n:=n) (m:=m) := by cases s <;> simp [labels]
  cases h : terminalAt G (G.terminal s) with
  | none =>
    have bad := List.find?_eq_none.mp h s mem
    simp at bad
  | some t =>
    have test := List.find?_some (p:=fun z => decide (G.terminal z = G.terminal s)) h
    have eq := G.terminal_injective (of_decide_eq_true test)
    exact congrArg some eq

private theorem terminalAt_none {v : Fin G.nV} (h : ¬ ∃ t, v = G.terminal t) :
    terminalAt G v = none := by
  apply List.find?_eq_none.mpr
  intro t _ ht
  exact h ⟨t,(of_decide_eq_true ht).symm⟩

theorem vertex_terminal (s : Terminal n m) : vertex G tag (G.terminal s) = site G (tag s) := by
  simp [vertex,terminalAt_root]

private theorem reflect_site {v : Fin G.nV} {t : Terminal p q}
    (eq : vertex G tag v = site G t) : ∃ s, v = G.terminal s ∧ tag s = t := by
  by_cases hv : ∃ s, v = G.terminal s
  · obtain ⟨s,rfl⟩ := hv
    rw [vertex_terminal] at eq
    exact ⟨s,rfl,Sum.inr.inj ((number G).injective eq)⟩
  · simp [vertex,terminalAt_none G hv,site] at eq

private theorem unique_ordinary {u v : Fin G.nV} (eq : vertex G tag u = vertex G tag v)
    (ordinary : ∀ t, vertex G tag u ≠ site G t) : u = v := by
  have hu : ¬ ∃ t, u = G.terminal t := by
    rintro ⟨t,rfl⟩
    exact ordinary (tag t) (vertex_terminal G tag t)
  have hv : ¬ ∃ t, v = G.terminal t := by
    rintro ⟨t,rfl⟩
    exact ordinary (tag t) (eq.trans (vertex_terminal G tag t))
  simpa [vertex,terminalAt_none G hu,terminalAt_none G hv] using eq

def network : Network p q where
  nV := Fintype.card (V (p := p) (q := q) G)
  nE := G.nE
  edge e := (vertex G tag (G.edge e).1, vertex G tag (G.edge e).2)
  terminal := site G
  terminal_injective := fun _ _ h => Sum.inr.inj ((number G).injective h)

private def step (x : Fin G.nE × Fin G.nV) :
    Fin (network G tag).nE × Fin (network G tag).nV := (x.1, vertex G tag x.2)

private theorem joins_image {e u v} (h : G.Joins e u v) :
    (network G tag).Joins e (vertex G tag u) (vertex G tag v) := by
  rcases h with h | h
  · left; simp [network,h]
  · right; simp [network,h]

private theorem lift_edge {e u v} (h : (network G tag).Joins e u v) :
    ∃ a b, vertex G tag a = u ∧ vertex G tag b = v ∧ G.Joins e a b := by
  rcases h with h | h
  · exact ⟨_,_,congrArg Prod.fst h,congrArg Prod.snd h,Or.inl (Prod.eta _)⟩
  · exact ⟨_,_,congrArg Prod.snd h,congrArg Prod.fst h,Or.inr (Prod.eta _)⟩

private theorem walk_image {u v} (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo u xs v) :
    (network G tag).WalksTo (vertex G tag u) (xs.map (step G tag)) (vertex G tag v) := by
  induction xs generalizing u with
  | nil => exact congrArg _ hw
  | cons x xs ih => exact ⟨joins_image G tag hw.1,ih hw.2⟩

private theorem lift_walk (xs : List (Fin G.nE × Fin (network G tag).nV)) {u v}
    (ne : xs ≠ []) (hw : (network G tag).WalksTo u xs v)
    (ordinary : ∀ w ∈ (xs.map Prod.snd).dropLast, ∀ t, w ≠ site G t) :
    ∃ a b ys, vertex G tag a = u ∧ vertex G tag b = v ∧ G.WalksTo a ys b ∧
      ys.map (step G tag) = xs := by
  induction xs generalizing u with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,edge⟩ := lift_edge G tag hw.1
    cases xs with
    | nil =>
      exact ⟨a,b,[(x.1,b)],ha,hb.trans hw.2,⟨edge,rfl⟩,by simp [step,hb]⟩
    | cons y ys =>
      obtain ⟨z,t,tail,hz,ht,hwalk,hmap⟩ :=
        ih (List.cons_ne_nil _ _) hw.2 (fun w mem => ordinary w (List.mem_cons_of_mem _ mem))
      have eq := unique_ordinary G tag (hb.trans hz.symm)
        (fun t => hb ▸ ordinary x.2 List.mem_cons_self t)
      subst z
      exact ⟨a,t,(x.1,b)::tail,ha,ht,⟨edge,hwalk⟩,by simp [step,hb,hmap]⟩

private theorem step_vertices (xs : List (Fin G.nE × Fin G.nV)) :
    ((xs.map (step G tag)).map Prod.snd) = (xs.map Prod.snd).map (vertex G tag) := by
  simp [List.map_map, step, Function.comp_def]

private theorem map_drop {α β : Type*} (f : α → β) (xs : List α) :
    (xs.map f).dropLast = xs.dropLast.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => exact congrArg (List.cons (f a)) ih

/-- Every proper path of the pooled network lifts along the same physical edges.
The two true endpoints are recovered from its first and last physical arms. -/
theorem lift_ordered_route (r : Route (network G tag)) :
    ∃ s : Route G, tag s.src = r.src ∧ tag s.dst = r.dst ∧
      s.steps.map Prod.fst = r.steps.map Prod.fst := by
  have ne : r.steps ≠ [] := by
    intro h
    have w := r.walksTo
    rw [h] at w
    exact r.distinct ((network G tag).terminal_injective w)
  obtain ⟨a,b,ys,ha,hb,walk,hmap⟩ := lift_walk G tag r.steps ne r.walksTo r.interior
  obtain ⟨s,rfl,hs⟩ := reflect_site G tag ha
  obtain ⟨t,rfl,ht⟩ := reflect_site G tag hb
  have nd := r.simple
  rw [← hmap,step_vertices,← ha] at nd
  change ((G.terminal s :: ys.map Prod.snd).map (vertex G tag)).Nodup at nd
  have proper : ∀ v ∈ (ys.map Prod.snd).dropLast, ∀ i, v ≠ G.terminal i := by
    rintro v hv i rfl
    apply r.interior (vertex G tag (G.terminal i)) _ (tag i) (vertex_terminal G tag i)
    rw [← hmap,step_vertices,map_drop]
    exact List.mem_map_of_mem hv
  let orig : Route G := ⟨s,t,fun h => r.distinct (hs.symm.trans ((congrArg tag h).trans ht)),
    ys,walk,List.Nodup.of_map _ nd,proper⟩
  refine ⟨orig,hs,ht,?_⟩
  simp [orig,← hmap,List.map_map,step,Function.comp_def]

theorem lift_route (r : Route (network G tag)) :
    ∃ s : Route G, tag s.src = r.src ∧ tag s.dst = r.dst ∧ ∀ e, s.uses e = r.uses e := by
  obtain ⟨s,src,dst,order⟩ := lift_ordered_route G tag r
  exact ⟨s,src,dst,fun e => congrArg (fun es : List (Fin G.nE) => es.contains e) order⟩

/-- A path whose two pooled labels differ projects to a proper path, using
only its own physical edges. Vertices identified by pooling are terminals. -/
theorem project_route (r : Route G) (ne : tag r.src ≠ tag r.dst) :
    ∃ s : Route (network G tag), s.src = tag r.src ∧ s.dst = tag r.dst ∧
      ∀ e, s.uses e = true → r.uses e = true := by
  have walk := walk_image G tag r.steps r.walksTo
  rw [vertex_terminal,vertex_terminal] at walk
  obtain ⟨s,hs,ht,sub⟩ := Sewing.route_of_walk (G := network G tag) ne _ walk (by
    intro w hw i he
    rw [step_vertices,map_drop] at hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,hj,_⟩ := reflect_site G tag he
    exact r.interior u hu j hj)
  refine ⟨s,hs,ht,?_⟩
  intro e used
  apply List.contains_iff_mem.mpr
  have := (sub.map Prod.fst).subset (List.contains_iff_mem.mp used)
  simpa [List.map_map,step,Function.comp_def] using this

/-- Ordinary vertices retain their original capacity degree. Unused
vertex slots introduced by pooling have degree zero. -/
theorem ordinary_degrees (c : Fin G.nE → ℕ) (P : Nat → Prop) (zero : P 0)
    (h : ∀ v, (∀ t, v ≠ G.terminal t) → P (degree G c v)) :
    ∀ v, (∀ t, v ≠ (network G tag).terminal t) → P (degree (network G tag) c v) := by
  intro v ord
  by_cases hv : ∃ u, vertex G tag u = v
  · obtain ⟨u,rfl⟩ := hv
    have test (z) : vertex G tag z = vertex G tag u ↔ z = u :=
      ⟨fun eq => (unique_ordinary G tag eq.symm ord).symm, fun eq => congrArg _ eq⟩
    have he := h u (by
      rintro i rfl
      exact ord (tag i) (vertex_terminal G tag i))
    simpa only [degree,network,test] using he
  · have none (z) : vertex G tag z ≠ v := fun eq => hv ⟨z,eq⟩
    simpa [degree,network,none] using zero

theorem innerEuler (c : Fin G.nE → ℕ) (h : InnerEuler G c) :
    InnerEuler (network G tag) c :=
  ordinary_degrees G tag c Even ⟨0,rfl⟩ h

end Multiflow.DoubleClique.Pooling
