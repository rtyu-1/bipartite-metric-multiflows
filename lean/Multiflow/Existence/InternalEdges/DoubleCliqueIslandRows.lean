import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Constant potential rows at an ordinary island in the free metric proof.
The root labels may have arbitrary part sizes. Distances in this file are
in doubled metric units. -/
namespace Multiflow.DoubleClique.Island

inductive Site (n m : ℕ)
  | center
  | left (a : Fin n)
  | right (b : Fin m)
  | midpoint (a : Fin n) (b : Fin m)

variable {n m : ℕ}

def leftPrice (i : Fin n) : Site n m → ℕ
  | .center => 2
  | .left a => if i = a then 0 else 4
  | .right _ => 2
  | .midpoint a _ => if i = a then 1 else 3

def rightPrice (j : Fin m) : Site n m → ℕ
  | .center => 2
  | .left _ => 2
  | .right b => if j = b then 0 else 4
  | .midpoint _ b => if j = b then 1 else 3

noncomputable def cost (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Site n m) : ℝ :=
  (∑ i, (leftPrice i s : ℝ) * x i) + ∑ j, (rightPrice j s : ℝ) * y j

private theorem sum_price {q : ℕ} (x : Fin q → ℝ) (a : Fin q) (u v : ℕ) :
    (∑ i, ((if i = a then u else v : ℕ) : ℝ) * x i) =
    (v : ℝ) * (∑ i, x i) + ((u : ℝ) - v) * x a := by
  have each (i : Fin q) : ((if i = a then u else v : ℕ) : ℝ) * x i =
      (v : ℝ) * x i + (if i = a then ((u : ℝ) - v) * x i else 0) := by
    split_ifs with h <;> ring
  simp_rw [each]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- The root dominance slack at a neutral (all-center) island. -/
noncomputable def dominance {q : ℕ} (x : Fin q → ℝ) (a : Fin q) : ℝ :=
  (∑ i, x i) - 2 * x a

/-- Natural labels give one dominance inequality, midpoints give the sum of
one inequality of each color. -/
theorem neutral_slack (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Site n m) :
    cost x y s - cost x y .center =
    match s with
    | .center => 0
    | .left a => 2 * dominance x a
    | .right b => 2 * dominance y b
    | .midpoint a b => dominance x a + dominance y b := by
  cases s <;> simp only [cost, leftPrice, rightPrice, sum_price, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ← Finset.mul_sum, dominance] <;> ring

theorem neutral_constant_feasible (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∀ s : Site n m, cost x y .center ≤ cost x y s) ↔
    (∀ i, 0 ≤ dominance x i) ∧ ∀ j, 0 ≤ dominance y j := by
  constructor
  · intro H
    constructor
    · intro i
      have h := H (.left i)
      have hs := neutral_slack x y (.left i)
      dsimp only at hs
      linarith
    · intro j
      have h := H (.right j)
      have hs := neutral_slack x y (.right j)
      dsimp only at hs
      linarith
  · rintro ⟨hx,hy⟩ s
    apply sub_nonneg.mp
    rw [neutral_slack]
    cases s with
    | center => exact le_rfl
    | left a => exact mul_nonneg (by norm_num) (hx a)
    | right b => exact mul_nonneg (by norm_num) (hy b)
    | midpoint a b => exact add_nonneg (hx a) (hy b)

/-- At a pure midpoint, pool the owner stubs and nonowner stubs in each color.
Compute its nine constant potential prices on the resulting four-root problem.
All inequalities reduce to equality of the two excesses and nonnegativity of
their common value. -/
theorem pure_constant_feasible (x y : Fin 2 → ℝ) :
    (∀ s : Site 2 2, cost x y (.midpoint 0 0) ≤ cost x y s) ↔
    (x 0 - x 1 = y 0 - y 1) ∧ 0 ≤ x 0 - x 1 := by
  constructor
  · intro H
    have hA := H (.left 0)
    have hB := H (.right 0)
    have hO := H .center
    norm_num [cost, leftPrice, rightPrice, Fin.sum_univ_two] at hA hB hO
    constructor <;> linarith
  · rintro ⟨heq,hpos⟩ s
    cases s with
    | center =>
      norm_num [cost, leftPrice, rightPrice, Fin.sum_univ_two]
      linarith
    | left i => fin_cases i <;> norm_num [cost, leftPrice, rightPrice, Fin.sum_univ_two] <;> linarith
    | right i => fin_cases i <;> norm_num [cost, leftPrice, rightPrice, Fin.sum_univ_two] <;> linarith
    | midpoint i j =>
      fin_cases i <;> fin_cases j <;>
        norm_num [cost, leftPrice, rightPrice, Fin.sum_univ_two] <;> linarith

end Multiflow.DoubleClique.Island
