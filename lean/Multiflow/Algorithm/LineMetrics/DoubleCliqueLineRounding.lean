import Multiflow.Model.Networks.Transshipment
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Integral scalar transshipment with no parity restriction, and rounding
the imbalances of a line with three terminals while preserving every cut. -/
namespace Multiflow.DoubleClique.LineFlow
open Multiflow.ThreeTerminal Finset

/-- Doubling supplies and demands in the parity-correct transshipment
theorem yields an even flow; dividing it by two gives every prescribed
integer balance on the unscaled network. -/
theorem signed_of_cuts {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (c : E → ℕ) (b : V → ℤ) (total : ∑ v, b v = 0)
    (cuts : ∀ X : Finset V, |∑ v ∈ X, b v| ≤ weightedBoundary l r c X) :
    ∃ j : E → ℤ, (∀ e, |j e| ≤ (c e : ℤ)) ∧ ∀ v, divergence l r j v = b v := by
  classical
  let d e := 2 * c e
  let q v := 2 * b v
  have deg v : weightedDegree l r d v = 2 * weightedDegree l r c v := by
    unfold weightedDegree
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases hl : l e = v <;> by_cases hr : r e = v <;> simp [d,hl,hr,mul_add]
  have bound X : weightedBoundary l r d X = 2 * weightedBoundary l r c X := by
    unfold weightedBoundary
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases h : l e ∈ X ↔ r e ∈ X <;> simp [d,h]
  obtain ⟨f,hf,hd⟩ := signedTransshipment l r d q
    (by simp [q,← mul_sum,total])
    (by intro v; rw [deg]; dsimp [q]; omega)
    (by intro X; rw [bound]; simpa [q,← mul_sum,abs_mul] using
          mul_le_mul_of_nonneg_left (cuts X) (by decide : (0:ℤ) ≤ 2))
  let j e := f e / 2
  have twice e : 2 * j e = f e := by
    have par := (hf e).2
    simp [d] at par
    dsimp [j]
    omega
  refine ⟨j,?_,?_⟩
  · intro e
    have lim := abs_le.mp (hf e).1
    simp only [d,Nat.cast_mul,Nat.cast_ofNat] at lim
    have one := twice e
    rw [abs_le]
    omega
  · intro v
    have dup : 2 * divergence l r j v = divergence l r f v := by
      unfold divergence
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases a : l e = v <;> by_cases t : r e = v <;> simp [a,t,mul_sub,twice]
    rw [hd] at dup
    dsimp [q] at dup
    omega

/-- Rounding the two extreme net inflows in opposite directions perturbs
each of the six nontrivial terminal shores by strictly less than one. -/
theorem three_shore_round (a b : ℝ) (u v w : Bool) :
    let A : ℤ := ⌊a⌋
    let B : ℤ := ⌈b⌉
    let R := (if u then a else 0) + (if v then b else 0) + (if w then -a-b else 0)
    let Z := (if u then A else 0) + (if v then B else 0) + (if w then -A-B else 0)
    |(Z:ℝ) - R| < 1 := by
  have a₁ := Int.floor_le a
  have a₂ := Int.lt_floor_add_one a
  have b₁ := Int.le_ceil b
  have b₂ := Int.ceil_lt_add_one b
  cases u <;> cases v <;> cases w <;> dsimp only <;> push_cast <;> rw [abs_lt] <;>
    constructor <;> (try simp only [if_pos rfl,if_true]) <;> linarith

end Multiflow.DoubleClique.LineFlow
