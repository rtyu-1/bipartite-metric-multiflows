import Multiflow.Complexity.Recursion.AlgorithmRecursionVisitBound

/-! Sum of (one plus the local score) over the numerically charged classifiers.
The credit for a repeated smaller shore is debited twice. -/
namespace Multiflow.Algorithm.Recursion

theorem weighted_leaf (b : Nat) : b+1≤visitBudget 0 b := by
  by_cases h : b=0
  · subst b; decide
  have sq := Nat.le_mul_of_pos_right b (by omega : 0<b)
  simp only [visitBudget,zero_add,one_mul]
  nlinarith

theorem weighted_one {b c : Nat} (decrease : c<b) :
    b+1+visitBudget 0 c≤visitBudget 0 b := by
  have h := unary_budget decrease
  simp only [visitBudget,zero_add,one_mul]
  nlinarith

theorem weighted_two {a d b : Nat} (ha : 0<a) (hd : 0<d) (fits : a+d≤b) :
    b+1+visitBudget 0 a+visitBudget 0 d≤visitBudget 0 b := by
  have h := components_budget (b:=b) (a:=a) (d:=d) [] ha hd (by simp;omega)
  simp at h
  simp only [visitBudget,zero_add,one_mul]
  nlinarith

theorem weighted_bridge {a d b : Nat} (small : a≤d) (lost : a+d<b) :
    b+1+visitBudget 0 a+visitBudget 0 d+visitBudget 0 a≤visitBudget 0 b := by
  have h := bridge_budget small lost
  simp only [visitBudget,zero_add,one_mul]
  nlinarith [Nat.zero_le (a*a)]

end Multiflow.Algorithm.Recursion
