import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity

/-! Lift a walk inside an island using one physical copy of each edge. -/
namespace Multiflow.DoubleClique.CutParity

variable {n m p q : ℕ} (G : Network n m)

theorem local_walk_inside (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (base v : ↥U)
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo base.val xs v.val)
    (inside : ∀ w ∈ xs.map Prod.snd, w ∈ U) :
    ∃ ys, (localNetwork G U label).WalksTo ((vertexNumber G U p q) (.inl base))
        ys ((vertexNumber G U p q) (.inl v)) ∧
      ∀ k ∈ ys.map Prod.fst, let e := ((copyNumber G).symm k).1
        (G.edge e).1 ∈ U ∧ (G.edge e).2 ∈ U := by
  let node (u : ↥U) := (vertexNumber G U p q) (.inl u)
  let copy (e : Fin G.nE) := (copyNumber G) (e, false)
  have lift_join {u w : ↥U} {e} (h : G.Joins e u.val w.val) :
      (localNetwork G U label).Joins (copy e) (node u) (node w) := by
    rcases h with eq | eq
    · left
      simp [localNetwork, copy, node, endpoint, eq, u.property, w.property]
    · right
      simp [localNetwork, copy, node, endpoint, eq, u.property, w.property]
  induction xs generalizing base with
  | nil =>
    have same : base = v := Subtype.ext walk
    subst base
    exact ⟨[], rfl, by simp⟩
  | cons z xs ih =>
    rcases z with ⟨e,w⟩
    have hw : w ∈ U := inside w (by simp)
    let u : ↥U := ⟨w, hw⟩
    obtain ⟨ys, rest, internal⟩ := ih u walk.2 (fun _ h => inside _ (List.mem_cons_of_mem _ h))
    have edgeIn : (G.edge e).1 ∈ U ∧ (G.edge e).2 ∈ U := by
      rcases walk.1 with eq | eq <;> simp [eq, hw, base.property]
    refine ⟨(copy e, node u) :: ys, ⟨lift_join (w := u) walk.1, rest⟩, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · simpa only [copy, Equiv.symm_apply_apply] using edgeIn
    · exact internal k h

end Multiflow.DoubleClique.CutParity
