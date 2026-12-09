import Multiflow.Model.Duality.DoubleCliquePrice

/-! Cut a simple supply path at a prescribed physical edge. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

private theorem split_walk_edge {s t : Fin G.nV} (e : Fin G.nE)
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo s xs t)
    (nd : (xs.map Prod.fst).Nodup) (used : e ∈ xs.map Prod.fst) :
    ∃ before after u v, xs = before ++ (e, v) :: after ∧
      G.WalksTo s before u ∧ G.Joins e u v ∧ G.WalksTo v after t ∧
      e ∉ before.map Prod.fst ∧ e ∉ after.map Prod.fst := by
  induction xs generalizing s with
  | nil => simp at used
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    have hnd := List.nodup_cons.mp nd
    by_cases he : e = f
    · subst f
      exact ⟨[], xs, s, w, rfl, rfl, walk.1, walk.2, by simp, hnd.1⟩
    · have tail : e ∈ xs.map Prod.fst := (List.mem_cons.mp used).resolve_left he
      obtain ⟨a, b, u, v, split, pre, hit, post, na, nb⟩ := ih walk.2 hnd.2 tail
      exact ⟨(f,w) :: a, b, u, v, congrArg ((f,w) :: ·) split, ⟨walk.1, pre⟩,
        hit, post, by simp [he, na], nb⟩

/-- The two oriented path fragments on either side of a used supply edge
avoid that edge. The physical edge identifier distinguishes parallel edges. -/
theorem split_used_edge (p : Route G) (e : Fin G.nE) (he : p.uses e = true) :
    ∃ before after u v, p.steps = before ++ (e, v) :: after ∧
      G.WalksTo (G.terminal p.src) before u ∧ G.Joins e u v ∧
      G.WalksTo v after (G.terminal p.dst) ∧
      e ∉ before.map Prod.fst ∧ e ∉ after.map Prod.fst :=
  split_walk_edge e p.steps p.walksTo (edges_nodup _ p.walksTo p.simple)
    (List.contains_iff_mem.mp he)

end Multiflow.DoubleClique
