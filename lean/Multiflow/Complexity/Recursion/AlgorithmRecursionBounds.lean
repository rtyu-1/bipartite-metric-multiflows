import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A quadratic budget for the recursion with one child or two sides of a bridge. -/
namespace Multiflow.Algorithm.Recursion
theorem unary_budget {b c : Nat} (h : c<b) : b+c*c≤b*b := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_lt h
  subst b
  nlinarith

theorem bridge_budget {b a d : Nat} (small : a≤d) (lost : a+d<b) :
    b + a*a + d*d + a*a + a*a ≤ b*b := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_lt lost
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le small
  subst b
  subst d
  nlinarith

private theorem square_list (sizes : List Nat) :
    (sizes.map fun n => n*n).sum ≤ sizes.sum*sizes.sum := by
  induction sizes with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    nlinarith

theorem components_budget {b a d : Nat} (xs : List Nat) (ha : 0<a) (hd : 0<d)
    (fits : a+d+xs.sum≤b) :
    b + a*a + d*d + (xs.map fun n => n*n).sum ≤ b*b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le fits
  subst b
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  subst a
  subst d
  have sq := square_list xs
  nlinarith [Nat.zero_le (x*y)]

theorem le_map_sum {α : Type*} (f : α→Nat) {x : α} {xs : List α} (mem : x∈xs) :
    f x≤(xs.map f).sum := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with h|h
    · simp [h]
    · simpa only [List.map_cons,List.sum_cons] using (ih h).trans (Nat.le_add_left _ _)

end Multiflow.Algorithm.Recursion
