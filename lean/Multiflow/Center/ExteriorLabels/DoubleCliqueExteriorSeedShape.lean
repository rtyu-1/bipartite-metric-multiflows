import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

/-! Numerical shape restrictions before normalizing the three physical
split witnesses. A split witness is canonical exactly at price minus two. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
open private barrier_chord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

theorem zero_chord_iff (s : Terminal n m) (U : Row n m) (i : Fin 3) :
    chords (pairing i) (fill s U) = 0 ↔ ∃ x, U = barrier s x i := by
  constructor
  · intro h
    fin_cases i <;>
      simp [chords,pairing,fill,CenterSplit.uncross,CenterSplit.outsidePair,
        Equiv.swap_apply_def,Fin.sum_univ_two,siteDist_eq_zero] at h
    · refine ⟨U 1,?_⟩; funext k; fin_cases k <;> simp_all [barrier]
    · refine ⟨U 0,?_⟩; funext k; fin_cases k <;> simp_all [barrier]
    · refine ⟨U 0,?_⟩; funext k; fin_cases k <;> simp_all [barrier]
  · rintro ⟨x,rfl⟩
    exact barrier_chord s x i

variable {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}

theorem Table.seed_normal_iff (T : Table s W F) (i : Fin 3) :
    F (W i) = -2 ↔ ∃ x, W i = barrier s x i := by
  rw [← zero_chord_iff,T.seed i]
  omega

def centerIndicator : Site n m → ℕ
  | .center => 1 | _ => 0

private theorem radius (x : Site n m) : siteDist .center x + midIndicator x + 2*centerIndicator x = 2 := by
  cases x <;> rfl

/-- Each midpoint consumes one unit of the chord budget and each center
consumes two. This uses the lower bound at the original star center. -/
theorem Table.chord_budget (T : Table s W F) (i : Fin 3) :
    chords (pairing i) (fill s (W i)) + ∑ j, (midIndicator (W i j) + 2*centerIndicator (W i j)) ≤ 4 := by
  have h := (T.seed_filter i).2.2.1 .center
  have root : siteDist .center (natural s) = 2 := by cases s <;> rfl
  simp [ExteriorPrice.star,fill,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,root] at h
  rw [Fin.sum_univ_three]
  have := radius (W i 0)
  have := radius (W i 1)
  have := radius (W i 2)
  omega

/-- The parity and first center tests already constrain sharp costs to
minus two through minus six. -/
theorem Table.seed_range (T : Table s W F) (i : Fin 3) : -6 ≤ F (W i) ∧ F (W i) ≤ -2 := by
  have b := T.chord_budget i
  have h := T.seed i
  omega

theorem Table.chord_four_natural (T : Table s W F) (i : Fin 3) (four : chords (pairing i) (fill s (W i)) = 4) :
    ∀ j, ∃ t : Terminal n m, W i j = natural t := by
  intro j
  have budget := T.chord_budget i
  rw [four] at budget
  have le := Finset.single_le_sum (f := fun j => midIndicator (W i j) + 2 * centerIndicator (W i j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  dsimp only at le
  have h : midIndicator (W i j) + 2 * centerIndicator (W i j) = 0 := by omega
  cases z : W i j with
  | center => simp [z,centerIndicator] at h
  | midpoint a b => simp [z,midIndicator] at h
  | left a => exact ⟨.inl a,rfl⟩
  | right b => exact ⟨.inr b,rfl⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
