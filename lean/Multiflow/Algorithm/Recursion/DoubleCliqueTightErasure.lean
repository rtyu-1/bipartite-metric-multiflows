import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! Erasing a loop in a tight terminal walk preserves every occurrence
of every positively priced edge and the color of each endpoint. -/
namespace Multiflow.DoubleClique.Sewing

private theorem sublist_cost_le {α : Type*} (l : α → ℕ) {xs ys : List α}
    (sub : xs.Sublist ys) : (xs.map l).sum ≤ (ys.map l).sum := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => simpa using ih.trans (Nat.le_add_left _ (l a))
  | cons₂ a _ ih => simpa using Nat.add_le_add_left ih (l a)

theorem count_eq_of_tight_sublist {α : Type*} [DecidableEq α] (l : α → ℕ)
    {xs ys : List α} (sub : xs.Sublist ys) (eq : (xs.map l).sum = (ys.map l).sum)
    (e : α) (pos : 0 < l e) : xs.count e = ys.count e := by
  induction sub with
  | slnil => rfl
  | cons a sub ih =>
    have le := sublist_cost_le l sub
    simp only [List.map_cons,List.sum_cons] at eq
    have zero : l a = 0 := by omega
    have ne : a ≠ e := fun h => by subst a; omega
    simpa [List.count_cons,ne,Ne.symm ne] using ih (by omega)
  | cons₂ a _ ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_left_cancel_iff] at eq
    simp [List.count_cons,ih eq]

variable {n m : ℕ} {G : Network n m}

private theorem walk_length_cast (l : Fin G.nE → ℕ) (N : ℕ)
    (xs : List (Fin G.nE × Fin G.nV)) :
    (xs.map (fun z => (l z.1 : ℝ) / N)).sum = (((xs.map (fun z => l z.1)).sum : ℕ) : ℝ) / N := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_div]

/-- Any proper route retained by loop erasure has the same positive-price
edge counts as a tight walk between the same two terminals. -/
theorem counts_of_tight_route_sublist (l : Fin G.nE → ℕ) {N : ℕ} (posN : 0 < N)
    (adm : Admissible G (fun e => (l e : ℝ) / N))
    {s t : Terminal n m} (xs : List (Fin G.nE × Fin G.nV))
    (tight : (xs.map (fun z => l z.1)).sum = N * dist s t)
    (p : Route G) (hs : p.src = s) (ht : p.dst = t) (sub : p.steps.Sublist xs) :
    ∀ e, 0 < l e → (p.steps.map Prod.fst).count e = (xs.map Prod.fst).count e := by
  have lower := adm.2 p
  rw [pathLength_eq_steps,walk_length_cast,hs,ht] at lower
  have hn : (0 : ℝ) < N := by exact_mod_cast posN
  have leR := (le_div_iff₀ hn).mp lower
  have le : N * dist s t ≤ (p.steps.map (fun z => l z.1)).sum := by
    rw [Nat.mul_comm]
    exact_mod_cast leR
  have eq := (sublist_cost_le (fun z : Fin G.nE × Fin G.nV => l z.1) sub).antisymm
    (tight ▸ le)
  intro e he
  apply count_eq_of_tight_sublist l (sub.map Prod.fst) _ e he
  simpa only [List.map_map, Function.comp_def] using eq

/-- Interior vertices are ordinary, so loop erasure leaves both true
endpoints unchanged. Even parallel positive-price sleeves are counted by
their original physical edge identifiers. -/
theorem route_of_tight_walk (l : Fin G.nE → ℕ) {N : ℕ} (posN : 0 < N)
    (adm : Admissible G (fun e => (l e : ℝ) / N))
    {s t : Terminal n m} (ne : s ≠ t) (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ i, v ≠ G.terminal i)
    (tight : (xs.map (fun z => l z.1)).sum = N * dist s t) :
    ∃ p : Route G, p.src = s ∧ p.dst = t ∧ p.steps.Sublist xs ∧
      ∀ e, 0 < l e → (p.steps.map Prod.fst).count e = (xs.map Prod.fst).count e := by
  obtain ⟨p,hs,ht,sub⟩ := route_of_walk ne xs walk proper
  exact ⟨p,hs,ht,sub,counts_of_tight_route_sublist l posN adm xs tight p hs ht sub⟩

end Multiflow.DoubleClique.Sewing
