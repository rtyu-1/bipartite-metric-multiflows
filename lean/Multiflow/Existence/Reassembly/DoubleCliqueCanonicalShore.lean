import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalCycleCut
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Isolating-shore accounting on the AAA/ABB incidence structure.
AAA sites have three active incidences and ABB sites have one. The
remaining incidences at an ABB site are the two edges of its cycle. -/
namespace Multiflow.DoubleClique.CanonicalCuts
open scoped Classical
variable {A B E T : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]

private theorem active_incidences (l r : E → A ⊕ B)
    (deg : ∀ v, (∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0))) =
      (match v with | .inl _ => 3 | .inr _ => 1 : ℕ)) (f : A ⊕ B → ℕ) :
    (∑ e, (f (l e) + f (r e))) = 3*(∑ a, f (.inl a)) + ∑ b, f (.inr b) := by
  calc
    _ = ∑ e, ∑ v, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0)) * f v := by
      simp [add_mul,ite_mul,Finset.sum_add_distrib]
    _ = ∑ v, (match v with | .inl _ => 3 | .inr _ => 1 : ℕ) * f v := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,deg]
    _ = _ := by rw [Fintype.sum_sum_type]; simp [Finset.mul_sum]

set_option maxHeartbeats 500000 in
/-- Every isolating shore pays twice the number of physical arms of its
root. The right side is exactly the doubled arm, active-edge and cycle
edge cut capacity in that color. -/
theorem shore_capacity [DecidableEq T] (color : T → Bool) (root : A ⊕ B → T)
    (l r : E → A ⊕ B) (next : Equiv.Perm B)
    (deg : ∀ v, (∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0))) =
      (match v with | .inl _ => 3 | .inr _ => 1 : ℕ))
    (same : ∀ e, color (root (l e)) = color (root (r e)))
    (diff : ∀ e, root (l e) ≠ root (r e))
    (alternate : ∀ v, color (root (.inr (next v))) = !color (root (.inr v)))
    (two : ∀ v, root (.inr v) ≠ root (.inr (next (next v))))
    (t : T) (X : A ⊕ B → Bool) :
    (∑ v, if root v = t then 2 else 0) ≤
      (∑ v, if color (root v) = color t ∧ X v ≠ decide (root v = t) then 2 else 0) +
      (∑ e, if color (root (l e)) = color t ∧ X (l e) ≠ X (r e) then 2 else 0) +
      (∑ i, if X (.inr i) = X (.inr (next i)) then 0 else 1) := by
  let H (v : A ⊕ B) : ℕ := if color (root v) = color t ∧ root v = t ∧ X v then 1 else 0
  let O (v : A ⊕ B) : ℕ := if color (root v) = color t ∧ root v ≠ t ∧ X v then 1 else 0
  let C (e : E) : ℕ := if color (root (l e)) = color t ∧ X (l e) ≠ X (r e) then 1 else 0
  let arm (v : A ⊕ B) : ℕ := if color (root v) = color t ∧ X v ≠ decide (root v = t) then 2 else 0
  let allRoot (v : A ⊕ B) : ℕ := if root v = t then 2 else 0
  have localArm (v) : allRoot v + 2*O v = arm v + 2*H v := by
    by_cases isRoot : root v = t <;> by_cases col : color (root v) = color t <;>
      cases state : X v <;> simp_all [allRoot,arm,O,H]
  have active (e) : H (l e) + H (r e) ≤ O (l e) + O (r e) + C e := by
    have s := same e
    have different := diff e
    by_cases col : color (root (l e)) = color t <;>
      by_cases a : root (l e) = t <;> by_cases b : root (r e) = t <;>
      cases x : X (l e) <;> cases y : X (r e) <;> simp_all [H,O,C]
  have aCount := Finset.sum_le_sum (s := Finset.univ) (fun e _ => active e)
  rw [active_incidences l r deg H,Finset.sum_add_distrib,active_incidences l r deg O] at aCount
  let cyc (i : B) : ℕ := if X (.inr i) = X (.inr (next i)) then 0 else 1
  have cCount : 2*(∑ i, H (.inr i)) ≤ 2*(∑ i,O (.inr i)) + ∑ i,cyc i :=
    cycle_boundary next (fun i => color (root (.inr i))) (fun i => root (.inr i))
      alternate two (color t) t (fun i => X (.inr i))
  have arms := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => localArm v)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at arms
  rw [Fintype.sum_sum_type O,Fintype.sum_sum_type H] at arms
  have paid (e) : (if color (root (l e)) = color t ∧ X (l e) ≠ X (r e) then 2 else 0) = 2*C e := by
    dsimp [C]
    split <;> decide
  change (∑ v,allRoot v) ≤ (∑ v,arm v) + _ + ∑ i,cyc i
  simp_rw [paid,← Finset.mul_sum]
  omega

end Multiflow.DoubleClique.CanonicalCuts
