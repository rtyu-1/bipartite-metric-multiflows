import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
import Multiflow.Complexity.Recursion.DoubleCliqueFrameReturnedRows

/-! The two-pole construction returns at most three path records per ordered
pair of physical edges. Padding or exchanging terminal parts maps each record
once. On a line metric the final flow decomposition gives the sharper linear
bound. -/
namespace Multiflow.DoubleClique.SmallPartCapacity

open AlgorithmCorrect Island
open private pull row eulerRow half from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity

variable {n m k : ℕ}

private theorem pull_length {G : Network n m} {p q : ℕ} (D : Padding G p q)
    (c : Fin G.nE → ℕ) (hk : 0 < k) (out : Output D.network c k) :
    (pull D c hk out).val.length = out.val.length := List.length_map _

private theorem twoEuler_length (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (G : Network 2 m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    (twoEuler hm lp ok G c eu).val.length ≤ 3 * G.nE^2 := by
  unfold twoEuler
  apply GeneratorReturnedRows.capacity_euler

private theorem twoGeneral_length (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (G : Network 2 m) (c : Fin G.nE → ℕ) :
    (twoGeneral hm lp ok G c).val.length ≤ 3 * G.nE^2 := by
  unfold twoGeneral
  apply GeneratorReturnedRows.capacity_general

private theorem eulerRow_length (hn : 0 < n) (hm : 0 < m) (small : n ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    (eulerRow hn hm small lp ok G c eu).val.length ≤ 3 * G.nE^2 := by
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · simpa [eulerRow, pull_length] using
      twoEuler_length hm lp ok (addLeft G).network c ((addLeft G).innerEuler c eu)
  · simpa [eulerRow] using twoEuler_length hm lp ok G c eu

private theorem generalRow_length (hn : 0 < n) (hm : 0 < m) (small : n ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) :
    (row hn small (twoGeneral hm lp ok) (by decide) G c).val.length ≤ 3 * G.nE^2 := by
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · simpa [row, pull_length] using twoGeneral_length hm lp ok (addLeft G).network c
  · simpa [row] using twoGeneral_length hm lp ok G c

theorem solveEuler_length (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    (solveEuler hn hm small lp ok G c eu).val.length ≤ 3 * G.nE^2 := by
  by_cases h : n ≤ 2
  · simpa only [solveEuler, dif_pos h] using eulerRow_length hn hm h lp ok G c eu
  · simpa only [solveEuler, dif_neg h, pull_length] using
      eulerRow_length hm hn (by omega) lp ok (swapParts G).network c ((swapParts G).innerEuler c eu)

theorem solveGeneral_length (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) :
    (solveGeneral hn hm small lp ok G c).val.length ≤ 3 * G.nE^2 := by
  by_cases line : n+m ≤ 3
  · exact (solveGeneral_length_of_line hn hm small line lp ok G c).trans
      (by nlinarith [Nat.le_mul_self G.nE])
  by_cases h : n ≤ 2
  · simpa only [solveGeneral, dif_neg line, half, dif_pos h] using
      generalRow_length hn hm h lp ok G c
  · simpa only [solveGeneral, dif_neg line, half, dif_neg h, pull_length] using
      generalRow_length hm hn (by omega) lp ok (swapParts G).network c

end Multiflow.DoubleClique.SmallPartCapacity
