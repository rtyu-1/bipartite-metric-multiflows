import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity

/-! Select the sharp output grid for every pair of nonempty terminal parts.
Only the large-part case uses the positive center classification. -/
namespace Multiflow.DoubleClique.WeightedSpectrumSolver

open AlgorithmCorrect SmallPartCapacity
variable {n m : ℕ}

abbrev LargeCenters := ∀ {a b : ℕ}, 3 ≤ a → 3 ≤ b → Classified a b

noncomputable def euler (hn : 0 < n) (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (centers : LargeCenters) (G : Network n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    Output G c (denominators n m).1 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).1 = 1 := by simp [denominators,small]; split <;> rfl
    rw [den]
    exact SmallPartCapacity.solveEuler hn hm small lp ok G c even
  · have a : 3 ≤ n := by omega
    have b : 3 ≤ m := by omega
    have total : ¬ n+m ≤ 3 := by omega
    simp only [denominators,if_neg total,if_neg small]
    exact AlgorithmCorrect.solveEuler (by omega) (by omega) lp ok (centers a b) G c even

noncomputable def general (hn : 0 < n) (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (centers : LargeCenters) (G : Network n m) (c : Fin G.nE → ℕ) :
    Output G c (denominators n m).2 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).2 = (if n+m ≤ 3 then 1 else 2) := by
      unfold denominators
      split <;> simp [*,small]
    rw [den]
    exact SmallPartCapacity.solveGeneral hn hm small lp ok G c
  · have a : 3 ≤ n := by omega
    have b : 3 ≤ m := by omega
    have total : ¬ n+m ≤ 3 := by omega
    simp only [denominators,if_neg total,if_neg small]
    exact AlgorithmCorrect.solveGeneral (by omega) (by omega) lp ok (centers a b) G c

end Multiflow.DoubleClique.WeightedSpectrumSolver
