import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The cut contribution of the inactive cycles of ABB vertices. Count
each physical cycle edge in its cyclic orientation. A length-two
segment joins the same color at different actual roots. -/
namespace Multiflow.DoubleClique.CanonicalCuts
open scoped Classical

private theorem segment_bound : ∀ (a b x y z : Bool), ¬ (a = true ∧ b = true) →
    (if a = true ∧ x then 1 else 0) + (if b = true ∧ z then 1 else 0) ≤
    (if a ≠ true ∧ x then 1 else 0) + (if b ≠ true ∧ z then 1 else 0) +
    (if x = y then 0 else 1) + (if y = z then 0 else 1) := by decide

/-- Twice as many selected-root ABB vertices as can be covered by
other-root ABB vertices must be paid for by crossing cycle edges. -/
theorem cycle_boundary {V T : Type*} [Fintype V] [DecidableEq T]
    (next : Equiv.Perm V) (blue : V → Bool) (root : V → T)
    (alternate : ∀ v, blue (next v) = !blue v)
    (different : ∀ v, root v ≠ root (next (next v)))
    (chosen : Bool) (t : T) (inside : V → Bool) :
    2 * (∑ v, if blue v = chosen ∧ root v = t ∧ inside v then 1 else 0) ≤
      2 * (∑ v, if blue v = chosen ∧ root v ≠ t ∧ inside v then 1 else 0) +
        ∑ v, if inside v = inside (next v) then 0 else 1 := by
  let own (v : V) : ℕ := if blue v = chosen ∧ root v = t ∧ inside v then 1 else 0
  let other (v : V) : ℕ := if blue v = chosen ∧ root v ≠ t ∧ inside v then 1 else 0
  let cross (v : V) : ℕ := if inside v = inside (next v) then 0 else 1
  let head (v : V) := if blue v = chosen then cross v else 0
  let tail (v : V) := if blue v = chosen then 0 else cross v
  have split (v : V) : head v + tail v = cross v := by
    by_cases h : blue v = chosen <;> simp [head,tail,h]
  have per (v : V) : own v + own (next (next v)) ≤
      other v + other (next (next v)) + head v + tail (next v) := by
    have two : blue (next (next v)) = blue v := by rw [alternate,alternate,Bool.not_not]
    have dis : ¬ (root v = t ∧ root (next (next v)) = t) :=
      fun h => different v (h.1.trans h.2.symm)
    have odd : blue (next v) = chosen ↔ blue v ≠ chosen := by
      rw [alternate]
      cases blue v <;> cases chosen <;> decide
    by_cases c : blue v = chosen
    · have back : blue (next v) ≠ chosen := fun h => (odd.mp h) c
      have tiny := segment_bound (decide (root v = t)) (decide (root (next (next v)) = t))
        (inside v) (inside (next v)) (inside (next (next v))) (by simpa using dis)
      simpa [own,other,head,tail,cross,two,c,back] using tiny
    · simp [own,other,head,tail,cross,two,c,odd.mpr c]
  have twice (f : V → ℕ) : (∑ v,f (next (next v))) = ∑ v,f v :=
    (Equiv.sum_comp next (fun v => f (next v))).trans (Equiv.sum_comp next f)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => per v)
  simp only [Finset.sum_add_distrib,twice,Equiv.sum_comp next tail] at sum
  change 2 * (∑ v,own v) ≤ 2 * (∑ v,other v) + ∑ v,cross v
  have edges : (∑ v,head v) + (∑ v,tail v) = ∑ v,cross v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => split v)
  omega

/-- The terminal, active, and inactive edge counts of the canonical
partition give a nonnegative surplus on every isolating shore. -/
theorem cut_surplus (aaaRoot aaaOther abbRoot abbOther x y cycle : ℕ)
    (rootInc : x ≤ 3 * aaaRoot + abbRoot)
    (otherInc : x + 2*y ≤ 3 * aaaOther + abbOther)
    (crossing : 2 * abbRoot ≤ 2 * abbOther + cycle) :
    4*x + 4*y ≤ 4*aaaRoot + 8*aaaOther + 4*abbOther + cycle := by omega

end Multiflow.DoubleClique.CanonicalCuts
