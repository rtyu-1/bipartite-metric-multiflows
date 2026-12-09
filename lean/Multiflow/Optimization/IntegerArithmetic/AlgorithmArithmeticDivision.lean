import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Euclidean division of graph-bounded integers in the exact-arithmetic
model. Each addition, subtraction and comparison on an operand costs one.
Counters and proof fields are instrumentation; the division algorithm reads
neither bits nor a logarithm of an operand. The positive-divisor procedure
doubles the divisor, then recovers one quotient digit on each return. -/
namespace Multiflow.Algorithm.ArithmeticDivision

structure Result (α : Type) where
  quot : α
  rem : α
  work : Nat
  deriving Repr, DecidableEq

private def digit (b : Nat) (large : Result Nat) : Result Nat :=
  let q := large.quot + large.quot
  if large.rem < b then ⟨q,large.rem,large.work+4⟩
  else ⟨q+1,large.rem-b,large.work+6⟩

/-- The nontrivial level pays for the initial test, doubling the divisor,
doubling the quotient and the remainder test. The high digit adds one
to the quotient and subtracts one divisor from the remainder. -/
def positive (a b : Nat) (hb : 0 < b) : Result Nat :=
  if a < b then ⟨0,a,1⟩
  else digit b (positive a (b+b) (by omega))
termination_by a+1-b
decreasing_by omega

/-- Specification in terms of multiplication and order. -/
theorem positive_spec (a b : Nat) (hb : 0<b) :
    let w := positive a b hb
    w.rem+b*w.quot=a ∧ w.rem<b := by
  rw [positive]
  split
  · rename_i h
    exact ⟨by simp,h⟩
  · have ih := positive_spec a (b+b) (by omega)
    let w := positive a (b+b) (by omega)
    change w.rem + (b+b)*w.quot = a ∧ w.rem < b+b at ih
    change (digit b w).rem+b*(digit b w).quot=a ∧ (digit b w).rem<b
    obtain ⟨eq,lt⟩ := ih
    rw [Nat.add_mul] at eq
    by_cases small : w.rem<b
    · simpa [digit,small,Nat.mul_add] using And.intro eq small
    · simp only [digit,if_neg small,Nat.mul_add,Nat.mul_one]
      constructor <;> omega
termination_by a+1-b
decreasing_by omega

theorem positive_work (k a b : Nat) (hb : 0<b) (bound : a < 2^k*b) :
    (positive a b hb).work ≤ 1+6*k := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero,one_mul] at bound
    rw [positive,if_pos bound]
  | succ k ih =>
    rw [positive]
    split
    · simp
    · have bd : a < 2^k*(b+b) := by
        simpa only [pow_succ,mul_assoc,two_mul] using bound
      have below := ih (b+b) (by omega) bd
      unfold digit
      split <;> dsimp <;> omega

/-- As in Lean's natural Euclidean division, dividing by zero yields quotient
zero and remainder equal to the dividend. The first comparison costs one. -/
def natural (a b : Nat) : Result Nat :=
  if h : 0<b then
    let q := positive a b h
    {q with work := q.work+1}
  else ⟨0,a,1⟩

theorem natural_spec (a b : Nat) : (natural a b).quot = a/b ∧ (natural a b).rem=a%b := by
  by_cases pos : 0<b
  · have h := positive_spec a b pos
    let w := positive a b pos
    change w.rem+b*w.quot=a ∧ w.rem<b at h
    have eq : a/b=w.quot := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w.quot b]; omega)
    have eu := Nat.div_add_mod a b
    rw [eq] at eu
    simp only [natural,dif_pos pos]
    exact ⟨eq.symm,by change w.rem=a%b; omega⟩
  · have bz : b=0 := by omega
    simp [bz,natural]

theorem natural_work_of_lt_pow (a b k : Nat) (bound : a < 2^k) :
    (natural a b).work ≤ 2+6*k := by
  by_cases pos : 0<b
  · have bd : a<2^k*b := bound.trans_le (Nat.le_mul_of_pos_right _ pos)
    have t := positive_work k a b pos bd
    simp only [natural,dif_pos pos]
    omega
  · simp [natural,pos]; omega

theorem natural_work (a b : Nat) : (natural a b).work ≤ 2+6*(Nat.log 2 a+1) :=
  natural_work_of_lt_pow _ _ _ (Nat.lt_pow_succ_log_self (by decide) _)
end Multiflow.Algorithm.ArithmeticDivision
