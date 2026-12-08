import Multiflow.Model.Networks.DoubleCliqueModel

/-! The three natural nomination profiles at an arm rooted at `s`.
The singleton port specifies the ordering in the two mixed profiles. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ}

/-- `A` denotes a root on the arm's side at distance two from `s` and
`B` denotes an opposite root. All `A` entries name the same root, whereas
the two `B` entries in `ABB` name different roots. -/
inductive NaturalArmPattern (s : Terminal n m) (t : Fin 3 → Terminal n m) : Prop
  | aaa (c : Terminal n m) (same : dist s c = 2) (labels : ∀ i, t i = c)
  | aab (c b : Terminal n m) (k : Fin 3) (same : dist s c = 2) (opp : dist s b = 1)
      (singleton : t k = b) (others : ∀ j, j ≠ k → t j = c)
  | abb (c b d : Terminal n m) (k : Fin 3) (same : dist s c = 2)
      (oppB : dist s b = 1) (oppD : dist s d = 1) (distinct : b ≠ d)
      (atK : t k = c) (atNext : t (k+1) = b) (atLast : t (k+2) = d)

private theorem root_color (u v : Terminal n m) (ne : v ≠ u) :
    dist u v = 1 ∨ dist u v = 2 := by
  cases u <;> cases v <;> simp_all [dist,eq_comm]

/-- Equal same-side nominations and distinct opposite nominations force
one of the three profiles, provided at least one port nominates the arm's side. -/
theorem naturalArmPattern_of_roots {s : Terminal n m} (t : Fin 3 → Terminal n m)
    (off : ∀ i, t i ≠ s) (same : ∃ i, dist s (t i) = 2)
    (sameEq : ∀ i j, i ≠ j → dist s (t i) = 2 → dist s (t j) = 2 → t i = t j)
    (oppNe : ∀ i j, i ≠ j → dist s (t i) = 1 → t i ≠ t j) : NaturalArmPattern s t := by
  obtain ⟨i,hi⟩ := same
  have color (j : Fin 3) := root_color s (t j) (off j)
  have label (j : Fin 3) (sameJ : dist s (t j) = 2) : t j = t i := by
    by_cases h : j = i
    · rw [h]
    · exact sameEq j i h sameJ hi
  have cover := (by decide +kernel : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2) i
  have sep := (by decide +kernel : ∀ i : Fin 3, i+1 ≠ i+2) i
  rcases color (i+1) with b | c₁ <;> rcases color (i+2) with d | c₂
  · exact .abb _ _ _ i hi b d (oppNe _ _ sep b) rfl rfl rfl
  · refine .aab _ _ (i+1) hi b rfl ?_
    intro j hj
    rcases cover j with rfl | rfl | rfl
    · rfl
    · contradiction
    · exact label _ c₂
  · refine .aab _ _ (i+2) hi d rfl ?_
    intro j hj
    rcases cover j with rfl | rfl | rfl
    · rfl
    · exact label _ c₁
    · contradiction
  · refine .aaa _ hi ?_
    intro j
    rcases cover j with rfl | rfl | rfl
    · rfl
    · exact label _ c₁
    · exact label _ c₂

end Multiflow.DoubleClique
