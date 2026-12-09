import Multiflow.Complexity.Arithmetic.DoubleCliqueSquareTwoArcs
import Mathlib.Tactic.FinCases

/-! Opposite terminals on each bank of the four-cycle give the two
binary strings 00,11 and 01,10 respectively. -/
namespace Multiflow.DoubleClique.LineFlow
variable {G : Network 2 2}

def squareBit (second : Bool) : Terminal 2 2 → Bool
  | .inl i => decide (i=1)
  | .inr j => if second then decide (j=0) else decide (j=1)

theorem square_distance (a b : Terminal 2 2) :
    (dist a b : ℝ) =
      |(if squareBit false b then 1 else 0 : ℝ) - (if squareBit false a then 1 else 0)| +
      |(if squareBit true b then 1 else 0 : ℝ) - (if squareBit true a then 1 else 0)| := by
  rcases a with a|a <;> rcases b with b|b <;> fin_cases a <;> fin_cases b <;>
    norm_num [dist,squareBit]

end Multiflow.DoubleClique.LineFlow
