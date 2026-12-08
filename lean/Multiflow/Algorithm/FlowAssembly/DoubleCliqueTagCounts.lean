import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup

/-! Edge multiplicities under cutting and tagging a simple supply path. -/
namespace Multiflow.DoubleClique.Island

private theorem disjoint_ids {k : ℕ} (j : Fin k) (i : Fin 4) :
    j.castAdd 4 ≠ i.natAdd k := by
  intro h
  have hval := congrArg Fin.val h
  change j.val = k + i.val at hval
  omega

private theorem right_inj (k : ℕ) : Function.Injective (@Fin.natAdd 4 k) := by
  intro i j h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change k + i.val = k + j.val at eq
  omega

private theorem count_old_on_tags {k : ℕ} (j : Fin k) (tags : List (Fin 4)) :
    (tags.map (Fin.natAdd k)).count (j.castAdd 4) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro mem
  obtain ⟨i, _, h⟩ := List.mem_map.mp mem
  exact disjoint_ids j i h.symm

private theorem count_tag_on_old {k : ℕ} (i : Fin 4) (old : List (Fin k)) :
    (old.map (Fin.castAdd 4)).count (i.natAdd k) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro mem
  obtain ⟨j, _, h⟩ := List.mem_map.mp mem
  exact disjoint_ids j i h

theorem tagCut_counts {k : ℕ} (a z : List (Fin k)) (e : Fin k) (i₁ i₂ : Fin 4)
    (us : List (Fin (k+4)))
    (sub : us.Sublist (a.map (Fin.castAdd 4) ++ [i₁.natAdd k, i₂.natAdd k] ++
      z.map (Fin.castAdd 4)))
    (nd : (a ++ e :: z).Nodup) :
    (∀ j : Fin k, us.count (j.castAdd 4) ≤ if j ≠ e ∧ j ∈ a ++ e :: z then 1 else 0) ∧
    (∀ i : Fin 4, us.count (i.natAdd k) ≤ ([i₁,i₂] : List (Fin 4)).count i) := by
  change us.Sublist (_ ++ [i₁,i₂].map (Fin.natAdd k) ++ _) at sub
  constructor
  · intro j
    have bound := sub.count_le (j.castAdd 4)
    simp only [List.count_append, count_old_on_tags, Nat.add_zero,
      List.count_map_of_injective _ _ (Fin.castAdd_injective k 4)] at bound
    have single := List.nodup_iff_count_le_one.mp nd j
    by_cases same : j = e
    · subst j
      simp only [List.count_append, List.count_cons_self] at single
      simp only [ne_eq, not_true_eq_false, false_and, if_false]
      omega
    · by_cases mem : j ∈ a ++ e :: z
      · rw [if_pos ⟨same, mem⟩]
        simp [List.count_append, List.count_cons, same, Ne.symm same] at single
        omega
      · have zero := List.count_eq_zero_of_not_mem mem
        simp [List.count_append, List.count_cons, same, Ne.symm same] at zero
        simp [mem]
        omega
  · intro i
    have bound := sub.count_le (i.natAdd k)
    simpa only [List.count_append, count_tag_on_old, Nat.zero_add, Nat.add_zero,
      List.count_map_of_injective _ _ (right_inj k)] using bound

theorem tagUncut_counts {k : ℕ} (old : List (Fin k)) (e : Fin k) (us : List (Fin (k+4)))
    (sub : us.Sublist (old.map (Fin.castAdd 4))) (nd : old.Nodup) (avoid : e ∉ old) :
    (∀ j : Fin k, us.count (j.castAdd 4) ≤ if j ≠ e ∧ j ∈ old then 1 else 0) ∧
    (∀ i : Fin 4, us.count (i.natAdd k) = 0) := by
  constructor
  · intro j
    have bound := sub.count_le (j.castAdd 4)
    rw [List.count_map_of_injective _ _ (Fin.castAdd_injective k 4)] at bound
    by_cases mem : j ∈ old
    · have ne : j ≠ e := fun he => avoid (he ▸ mem)
      simpa [ne, mem] using bound.trans (List.nodup_iff_count_le_one.mp nd j)
    · simpa [mem, List.count_eq_zero_of_not_mem mem] using bound
  · intro i
    have bound := sub.count_le (i.natAdd k)
    simpa only [count_tag_on_old, Nat.le_zero] using bound

end Multiflow.DoubleClique.Island
