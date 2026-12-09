import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Number of determinant changes for the Model II refinement. -/
namespace Multiflow.Algorithm.ArithmeticCone

/-- Only genuine pivots contribute to the trace length. The final value
can be used as the end of any prefix. -/
inductive Trace (k : Nat) : Nat → Nat → Nat → Prop
  | nil (d : Nat) : Trace k d d 0
  | step {d g y n} (falls : g < d) (contracts : k*g+d ≤ k*d) (tail : Trace k g y n) :
      Trace k d y (n+1)

theorem Trace.order {k d y n : Nat} (t : Trace k d y n) :
    y ≤ d ∧ k*y+n*y ≤ k*d := by
  induction t with
  | nil => simp
  | @step d g y n drop shrink _ ih =>
    obtain ⟨end_le,sum⟩ := ih
    constructor
    · omega
    · rw [Nat.succ_mul]
      omega

theorem Trace.split {k d y n m : Nat} (t : Trace k d y n) (le : m ≤ n) :
    ∃ z, Trace k d z m ∧ Trace k z y (n-m) := by
  induction m generalizing d n with
  | zero => exact ⟨d,.nil d,by simpa using t⟩
  | succ m ih =>
    cases t with
    | nil => omega
    | @step d g y n drop shrink tail =>
      obtain ⟨z,left,right⟩ := ih tail (by omega)
      exact ⟨z,.step drop shrink left,by simpa only [Nat.add_sub_add_right] using right⟩

theorem Trace.dyadic {k d y n : Nat} (t : Trace k d y n) (hk : 0 < k) (hy : 0 < y)
    (L : Nat) (small : d ≤ 2^L) : n ≤ k*L := by
  induction L generalizing d n with
  | zero =>
    simp only [pow_zero] at small
    cases t with
    | nil => simp
    | step h _ tail => have := tail.order.1; omega
  | succ L ih =>
    by_cases enough : k ≤ n
    · obtain ⟨z,first,last⟩ := t.split enough
      have bound := first.order.2
      have half : k*(2*z) ≤ k*d := by
        simpa only [show 2*z=z+z by omega,Nat.mul_add] using bound
      have hz : 2*z ≤ d := Nat.le_of_mul_le_mul_left half hk
      rw [pow_succ] at small
      have tail := ih last (by omega)
      rw [Nat.mul_succ]
      omega
    · rw [Nat.mul_succ]
      omega

theorem Trace.rounds {p d n : Nat} (t : Trace (4*p) d 1 n) (hp : 0 < p) :
    n ≤ 4*p*Nat.clog 2 d :=
  t.dyadic (by omega) (by decide) _ (Nat.le_pow_clog (by decide) d)

end Multiflow.Algorithm.ArithmeticCone
