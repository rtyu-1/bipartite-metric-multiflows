import Multiflow.Model.TerminalMetrics.DoubleCliqueSingleCut
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Orient a used terminal tag and recover the adjacent physical walk. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

private theorem walk_end {s t : Fin G.nV} {xs : List (Fin G.nE × Fin G.nV)}
    (walk : G.WalksTo s xs t) : (xs = [] ∧ s = t) ∨ t ∈ xs.map Prod.snd := by
  induction xs generalizing s with
  | nil => exact .inl ⟨rfl, walk⟩
  | cons x xs ih =>
    right
    rcases ih walk.2 with ⟨_, h⟩ | h
    · exact List.mem_cons.mpr (.inl h.symm)
    · exact List.mem_cons.mpr (.inr h)

/-- Since a terminal cannot be internal to a route, its tagged edge can
only enter the destination or leave the source. -/
theorem tag_at_end {e : Fin G.nE} {red : Bool → Fin n} {blue : Bool → Fin m}
    (p : Route (tagNetwork e red blue)) (i : Fin 4) (gate : Fin G.nV)
    (t : Terminal n m) (arm : tagPair e red blue i = (gate, G.terminal t))
    (used : p.uses (i.natAdd G.nE) = true) :
    (∃ before : List (Fin (G.nE+4) × Fin G.nV),
      p.steps = before ++ [(i.natAdd G.nE, G.terminal t)] ∧
      (tagNetwork e red blue).WalksTo (G.terminal p.src) before gate ∧ p.dst = t) ∨
    (∃ after : List (Fin (G.nE+4) × Fin G.nV), p.steps = (i.natAdd G.nE, gate) :: after ∧
      (tagNetwork e red blue).WalksTo gate after (G.terminal p.dst) ∧ p.src = t) := by
  obtain ⟨before, after, u, v, cut, front, join, back, _, _⟩ :=
    split_used_edge p (i.natAdd G.nE) used
  simp only [Network.Joins, tagNetwork, Fin.addCases_right, arm] at join
  rcases join with into | away
  · obtain ⟨hu, hv⟩ := Prod.mk.inj into
    subst u
    subst v
    cases after with
    | nil =>
      exact .inl ⟨before, cut, front, G.terminal_injective back.symm⟩
    | cons x after =>
      exfalso
      apply p.interior (G.terminal t) _ t rfl
      rw [cut]
      simp [List.dropLast_append_cons]
  · obtain ⟨hv, hu⟩ := Prod.mk.inj away
    subst u
    subst v
    rcases walk_end front with ⟨rfl, eq⟩ | mem
    · exact .inr ⟨after, cut, back, G.terminal_injective eq⟩
    · exfalso
      apply p.interior (G.terminal t) _ t rfl
      rw [cut]
      simp only [List.map_append, List.map_cons, List.dropLast_append_cons, List.mem_append]
      exact Or.inl mem

end Multiflow.DoubleClique.Island
