import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! Choose the number of short-step blocks by rational comparisons and
halving. The ceiling logarithm specifies the result in the proof. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral

private abbrev bits (q : ℚ) := Nat.clog 2 ⌈q⌉₊

private theorem bits_le_iff (q : ℚ) (k : Nat) : bits q ≤ k ↔ q ≤ (2:ℚ)^k := by
  rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2), Nat.ceil_le]
  norm_cast

private theorem bits_half (q : ℚ) (h : ¬ q ≤ 1) : bits (q/2) + 1 = bits q := by
  have ub := (bits_le_iff (q/2) _).mp (le_refl _)
  have upper : bits q ≤ bits (q/2) + 1 := (bits_le_iff _ _).mpr (by rw [pow_succ]; linarith)
  cases e : bits q with
  | zero =>
    have qle := (bits_le_iff q 0).mp e.le
    simp only [pow_zero] at qle
    contradiction
  | succ k =>
    have qle := (bits_le_iff q (k+1)).mp e.le
    rw [pow_succ] at qle
    have hk : bits (q/2) ≤ k := (bits_le_iff _ _).mpr (by linarith)
    omega

structure BlockCount (q : ℚ) where
  blocks : Nat
  correct : blocks = Nat.clog 2 ⌈q⌉₊
  ops : Nat
  ops_eq : ops = 2*blocks+1

private def nextBlock (q : ℚ) (h : ¬ q ≤ 1) (tail : BlockCount (q/2)) : BlockCount q :=
  ⟨tail.blocks+1, by rw [tail.correct]; exact bits_half q h,
    tail.ops+2, by rw [tail.ops_eq]; omega⟩

/-- A comparison ends the loop. Every other visit also divides by two.
The decreasing ceiling logarithm occurs only in the termination proof. -/
def countBlocks (q : ℚ) : BlockCount q :=
  if h : q ≤ 1 then
    ⟨0, Nat.eq_zero_of_le_zero ((bits_le_iff q 0).mpr (by simpa using h)) |>.symm, 1, rfl⟩
  else
    nextBlock q h (countBlocks (q/2))
termination_by bits q
decreasing_by have := bits_half q h; omega

end Multiflow.AlgorithmArithmetic.InitialCentral
