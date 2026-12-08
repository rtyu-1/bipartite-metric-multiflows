import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalIsland
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! Restrict an ordered physical route to its visits to an actual ordinary
island. A visit retains both crossing edges, their exterior endpoints and
the entire interior walk, including the case of coincident gates. -/
namespace Multiflow.DoubleClique.CutParity.Restriction

open Island
variable {n m p q : ℕ} {G : Network n m}

structure Visit (G : Network n m) (U : Finset (Fin G.nV)) where
  src : Fin G.nV
  dst : Fin G.nV
  src_out : src ∉ U
  dst_out : dst ∉ U
  a : ↥U
  b : ↥U
  enter : Fin G.nE
  leave : Fin G.nE
  entered : G.Joins enter src a
  left : G.Joins leave b dst
  mid : PhysicalSteps G
  inside : ∀ v ∈ mid.map Prod.snd, v ∈ U
  walk : G.WalksTo a mid b

def Visit.steps {U} (v : Visit G U) : PhysicalSteps G :=
  (v.enter,v.a.val) :: (v.mid ++ [(v.leave,v.dst)])

private theorem walk_append {u v w : Fin G.nV} {xs ys : PhysicalSteps G}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z xs ih => exact ⟨h.1,ih h.2⟩

theorem Visit.walks {U} (v : Visit G U) : G.WalksTo v.src v.steps v.dst :=
  ⟨v.entered,walk_append v.walk (show G.WalksTo v.b.val [(v.leave,v.dst)] v.dst from ⟨v.left,rfl⟩)⟩

def visible (G : Network n m) (U : Finset (Fin G.nV)) (e : Fin G.nE) : Bool :=
  decide ((G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U)

private theorem visible_iff {U : Finset (Fin G.nV)} {u v : Fin G.nV} {e : Fin G.nE}
    (j : G.Joins e u v) : visible G U e = true ↔ u ∈ U ∨ v ∈ U := by
  rcases j with h | h <;> simp [visible,h,or_comm]

theorem Visit.visible_steps {U} (v : Visit G U) (z : Fin G.nE × Fin G.nV) (hz : z ∈ v.steps) :
    visible G U z.1 = true := by
  rcases List.mem_cons.mp hz with rfl | tail
  · exact (visible_iff v.entered).mpr (Or.inr v.a.property)
  rcases List.mem_append.mp tail with inner | endp
  · have walk_inside (xs : PhysicalSteps G) {s t}
        (walk : G.WalksTo s xs t) (inside : ∀ v ∈ xs.map Prod.snd, v ∈ U)
        (mem : z ∈ xs) : visible G U z.1 = true := by
      induction xs generalizing s with
      | nil => simp at mem
      | cons x xs ih =>
        rcases List.mem_cons.mp mem with rfl | h
        · exact (visible_iff walk.1).mpr (Or.inr (inside z.2 (by simp)))
        · exact ih walk.2 (fun w hw => inside w (List.mem_cons_of_mem _ hw)) h
    exact walk_inside v.mid v.walk v.inside inner
  · obtain rfl := List.mem_singleton.mp endp
    exact (visible_iff v.left).mpr (Or.inl v.b.property)

/-- From a gate inside U, follow the given walk to its first exit. -/
private theorem first_exit (U : Finset (Fin G.nV)) (xs : PhysicalSteps G) {s t}
    (walk : G.WalksTo s xs t) (hin : s ∈ U) (hout : t ∉ U) :
    ∃ mid b e z tail, xs = mid ++ (e,z)::tail ∧ G.WalksTo s mid b ∧
      b ∈ U ∧ (∀ v ∈ mid.map Prod.snd, v ∈ U) ∧ G.Joins e b z ∧
      z ∉ U ∧ G.WalksTo z tail t := by
  induction xs generalizing s with
  | nil => exact (hout (show t ∈ U from (show s = t from walk) ▸ hin)).elim
  | cons x xs ih =>
    by_cases hx : x.2 ∈ U
    · obtain ⟨mid,b,e,z,tail,eq,front,bin,inside,arm,out,back⟩ := ih walk.2 hx
      exact ⟨x::mid,b,e,z,tail,congrArg (x :: ·) eq,⟨walk.1,front⟩,bin,
        List.forall_mem_cons.mpr ⟨hx,inside⟩,arm,out,back⟩
    · exact ⟨[],s,x.1,x.2,xs,rfl,rfl,hin,by simp,walk.1,hx,walk.2⟩

def occurs {U} (v : Visit G U) (s : Fin G.nV) (xs : PhysicalSteps G) (t : Fin G.nV) : Prop :=
  ∃ before after, xs = before ++ v.steps ++ after ∧
    G.WalksTo s before v.src ∧ G.WalksTo v.dst after t

/-- The visits reconstruct exactly the ordered subsequence of original
steps meeting U; each visit also occurs contiguously in the source walk. -/
theorem partition (U : Finset (Fin G.nV)) (xs : PhysicalSteps G) {s t}
    (walk : G.WalksTo s xs t) (sout : s ∉ U) (tout : t ∉ U) :
    ∃ V : List (Visit G U),
      V.flatMap Visit.steps = xs.filter (fun z => visible G U z.1) ∧
      ∀ v ∈ V, occurs v s xs t := by
  cases xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs =>
    by_cases hx : x.2 ∈ U
    · obtain ⟨mid,b,e,z,tail,eq,front,bin,inside,arm,out,back⟩ :=
        first_exit U xs walk.2 hx tout
      let v : Visit G U := ⟨s,z,sout,out,⟨x.2,hx⟩,⟨b,bin⟩,x.1,e,walk.1,arm,mid,inside,front⟩
      have shape : x::xs = v.steps ++ tail := by simp [Visit.steps,v,eq]
      have len : tail.length < (x::xs).length := by simp [eq]; omega
      obtain ⟨V,ids,occ⟩ := partition U tail back out tout
      refine ⟨v::V,?_,?_⟩
      · rw [shape,List.filter_append,List.filter_eq_self.mpr v.visible_steps]
        simp [ids]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | h
        · exact ⟨[],tail,shape,rfl,back⟩
        · obtain ⟨pre,post,part,hpre,hpost⟩ := occ w h
          exact ⟨v.steps ++ pre,post,by rw [shape,part]; simp [List.append_assoc],
            walk_append v.walks hpre,hpost⟩
    · have invisible : visible G U x.1 = false :=
        Bool.eq_false_iff.mpr (fun h => ((visible_iff walk.1).mp h).elim sout hx)
      obtain ⟨V,ids,occ⟩ := partition U xs walk.2 hx tout
      refine ⟨V,by simpa [invisible] using ids,?_⟩
      intro w hw
      obtain ⟨pre,post,part,hpre,hpost⟩ := occ w hw
      exact ⟨x::pre,post,by rw [part]; rfl,⟨walk.1,hpre⟩,hpost⟩
termination_by xs.length

noncomputable def routesVisits (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
    (r : Route G) : List (Visit G U) :=
  (partition U r.steps r.walksTo (ordinary r.src) (ordinary r.dst)).choose

theorem visits_edges (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U) (r : Route G) :
    (routesVisits U ordinary r).flatMap Visit.steps = r.steps.filter (fun z => visible G U z.1) :=
  (partition U r.steps r.walksTo (ordinary r.src) (ordinary r.dst)).choose_spec.1

theorem visits_occur (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U) (r : Route G)
    (v : Visit G U) (mem : v ∈ routesVisits U ordinary r) :
    occurs v (G.terminal r.src) r.steps (G.terminal r.dst) :=
  (partition U r.steps r.walksTo (ordinary r.src) (ordinary r.dst)).choose_spec.2 v mem

noncomputable def copyEdge {G : Network n m} (e : Fin G.nE) (d : Bool) :
    Fin (Fintype.card (Fin G.nE × Bool)) := copyNumber G (e,d)

private noncomputable def localNode (U : Finset (Fin G.nV)) (h : Terminal p q)
    (v : Fin G.nV) : Fin (Fintype.card (LocalVertex G U p q)) :=
  vertexNumber G U p q (endpoint G U h v)

private theorem localJoin (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (d : Bool) {e u v} (j : G.Joins e u v) :
    (localNetwork G U label).Joins (copyEdge (G := G) e d)
      (localNode U (label e d) u) (localNode U (label e d) v) := by
  rcases j with h | h
  · left; simp [localNetwork,copyEdge,h,localNode]
  · right; simp [localNetwork,copyEdge,h,localNode]

private noncomputable def projectStep (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (choose : Fin G.nE → Bool)
    (x : Fin G.nE × Fin G.nV) :
    Fin (localNetwork G U label).nE × Fin (localNetwork G U label).nV :=
  (copyEdge (G := G) x.1 (choose x.1), localNode U (label x.1 (choose x.1)) x.2)

private theorem project_mid (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (choose : Fin G.nE → Bool) (xs : PhysicalSteps G) (u v : ↥U)
    (walk : G.WalksTo u.val xs v.val) (inside : ∀ w ∈ xs.map Prod.snd, w ∈ U) :
    (localNetwork G U label).WalksTo ((vertexNumber G U p q) (.inl u))
      (xs.map (projectStep U label choose)) ((vertexNumber G U p q) (.inl v)) := by
  induction xs generalizing u with
  | nil =>
    exact congrArg (fun w => (vertexNumber G U p q) (.inl w)) (Subtype.ext walk)
  | cons x xs ih =>
    have hx : x.2 ∈ U := inside x.2 (by simp)
    have tail := ih ⟨x.2,hx⟩ walk.2 (fun w hw => inside w (List.mem_cons_of_mem _ hw))
    have head := localJoin U label (choose x.1) walk.1
    simp only [localNode,endpoint,u.property,hx,dif_pos] at head
    exact ⟨by simpa [projectStep,localNode,endpoint,hx] using head,
      by simpa [projectStep,localNode,endpoint,hx] using tail⟩

abbrev routeIds {H : Network p q} (R : List (Route H)) :=
  ((R.flatMap Route.steps).map Prod.fst)

abbrev routeReward {H : Network p q} (R : List (Route H)) :=
  (R.map fun r => dist r.src r.dst).sum

/-- Attach the two physical boundary copies, with their assigned labels,
to the specified copy of every interior edge. Loop erasure and splitting
at terminals preserve the original edge-ID subsequence. -/
theorem Visit.project {U : Finset (Fin G.nV)} (v : Visit G U)
    (label : Fin G.nE → Bool → Terminal p q) (choose : Fin G.nE → Bool) :
    ∃ R : List (Route (localNetwork G U label)),
      (routeIds R).Sublist (v.steps.map fun x => copyEdge (G := G) x.1 (choose x.1)) ∧
      dist (label v.enter (choose v.enter)) (label v.leave (choose v.leave)) ≤ routeReward R := by
  let src := label v.enter (choose v.enter)
  let dst := label v.leave (choose v.leave)
  let J := localNetwork G U label
  let step := projectStep U label choose
  have entry := localJoin U label (choose v.enter) v.entered
  have exitArm := localJoin U label (choose v.leave) v.left
  have core := project_mid U label choose v.mid v.a v.b v.walk v.inside
  have arr : J.WalksTo ((vertexNumber G U p q) (.inl v.b))
      [step (v.leave,v.dst)] (J.terminal dst) := by
    refine ⟨?_,?_⟩
    · simpa [J,step,projectStep,localNode,endpoint,v.b.property,v.dst_out] using exitArm
    · change localNode U dst v.dst = J.terminal dst
      simp [localNode,endpoint,v.dst_out,J,localNetwork]
  have full : J.WalksTo (J.terminal src) (v.steps.map step) (J.terminal dst) := by
    change J.Joins _ (J.terminal src) _ ∧ J.WalksTo _ ((v.mid ++ [(v.leave,v.dst)]).map step) _
    refine ⟨?_,?_⟩
    · simpa [J,src,step,projectStep,localNode,endpoint,v.src_out,v.a.property,localNetwork] using entry
    · simpa [List.map_append,step,projectStep,localNode,endpoint,v.a.property] using
        (walk_append (G := J) core arr)
  obtain ⟨R,sub,score⟩ := Sewing.routes_of_walk src dst _ full
  refine ⟨R,?_,score⟩
  simpa only [List.map_map,Function.comp_def,step,projectStep] using sub.map Prod.fst

/-- Simultaneously realize the visits of one original path at the chosen
copy assignment. No feasibility or optimality assumption is used. -/
theorem project_route (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
    (label : Fin G.nE → Bool → Terminal p q) (choose : Fin G.nE → Bool) (r : Route G) :
    ∃ R : List (Route (localNetwork G U label)),
      (routeIds R).Sublist ((r.steps.filter fun z => visible G U z.1).map
        fun x => copyEdge (G := G) x.1 (choose x.1)) ∧
      ((routesVisits U ordinary r).map fun v =>
        dist (label v.enter (choose v.enter)) (label v.leave (choose v.leave))).sum ≤ routeReward R := by
  rw [← visits_edges U ordinary r]
  induction routesVisits U ordinary r with
  | nil => exact ⟨[],List.Sublist.refl _,le_rfl⟩
  | cons v V ih =>
    obtain ⟨R,sub,score⟩ := v.project label choose
    obtain ⟨S,sseq,ss⟩ := ih
    exact ⟨R ++ S,by simpa [routeIds,List.flatMap_append] using sub.append sseq,
      by simpa [routeReward,List.sum_append] using Nat.add_le_add score ss⟩

end Multiflow.DoubleClique.CutParity.Restriction
