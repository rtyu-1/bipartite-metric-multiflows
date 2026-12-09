import Multiflow.Complexity.Recursion.AlgorithmRecursionBounds

/-! A single potential bounds all physical classifier visits, including
same-score isolate deletions and a possible repeat of the smaller bridge shore. -/
namespace Multiflow.Algorithm.Recursion

def visitBudget (vertices score : Nat) : Nat := (vertices+1)*(4*score*score+1)

theorem visitBudget_pos (v b : Nat) : 0<visitBudget v b := Nat.mul_pos (by omega) (by omega)

theorem visitBudget_mono {v w b c : Nat} (sites : v≤w) (weight : b≤c) : visitBudget v b≤visitBudget w c :=
  Nat.mul_le_mul (by omega) (by nlinarith [Nat.mul_self_le_mul_self weight])

theorem visitBudget_one {v w b c : Nat} (sites : w≤v) (weight : c≤b) (strict : c<b ∨ w<v) :
    1+visitBudget w c≤visitBudget v b := by
  rcases strict with h|h
  · have high : 4*c*c+1<4*b*b+1 := by nlinarith [Nat.mul_self_lt_mul_self h]
    have x := Nat.mul_lt_mul_of_pos_left high (by omega : 0<v+1)
    have y : visitBudget w c≤visitBudget v c := visitBudget_mono sites le_rfl
    unfold visitBudget at *;omega
  · have x := Nat.mul_lt_mul_of_pos_right (by omega : w+1<v+1) (by omega : 0<4*c*c+1)
    have y : visitBudget v c≤visitBudget v b := visitBudget_mono le_rfl weight
    unfold visitBudget at *;omega

theorem visitBudget_two {v a d b : Nat} (ha : 0<a) (hd : 0<d) (sum : a+d≤b) :
    1+visitBudget v a+visitBudget v d≤visitBudget v b := by
  have h := components_budget (b:=b) (a:=a) (d:=d) [] ha hd (by simp;omega)
  simp at h
  have scaled := Nat.mul_le_mul_left (v+1) (by nlinarith : 1+(4*a*a+1)+(4*d*d+1)≤4*b*b+1)
  unfold visitBudget
  simp only [Nat.mul_add,Nat.mul_one] at scaled ⊢;omega

theorem visitBudget_bridge {v a d b : Nat} (small : a≤d) (lost : a+d<b) :
    1+visitBudget v a+visitBudget v d+visitBudget v a≤visitBudget v b := by
  have h := bridge_budget small lost
  have units : 1+(4*a*a+1)+(4*d*d+1)+(4*a*a+1)≤4*b*b+1 := by
    nlinarith [Nat.zero_le (a*a)]
  have scaled := Nat.mul_le_mul_left (v+1) units
  unfold visitBudget;simp only [Nat.mul_add,Nat.mul_one] at scaled ⊢;omega
end Multiflow.Algorithm.Recursion
