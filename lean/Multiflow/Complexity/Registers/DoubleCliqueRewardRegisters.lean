import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! The path objective can use edges of many different capacities. Bound its
intermediate sums by the largest input capacity and the number of edges,
independently of the number of paths and of the order of summation. -/
namespace Multiflow.DoubleClique.PathBitSize

open GeneratorAssembly RawPaths
open private loadUnits_le sublist_loadUnits_le reward_le_load reduced_le
  from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

variable {p q : ℕ} {G : Network p q}

def rewardWidth (c : Fin G.nE → ℕ) : ℕ :=
  G.nE.size + (Finset.univ.sup c).size + 3

private theorem eight_times_capacity (c : Fin G.nE → ℕ) :
    8 * (∑ e, c e) < 2 ^ rewardWidth (G := G) c := by
  let M := Finset.univ.sup c
  have total : (∑ e, c e) ≤ G.nE * M := by
    calc
      _ ≤ ∑ _e : Fin G.nE, M := Finset.sum_le_sum fun e he => Finset.le_sup (f := c) he
      _ = _ := by simp
  have product : G.nE * M < 2 ^ G.nE.size * 2 ^ M.size :=
    (Nat.mul_le_mul_left _ (Nat.lt_size_self M).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))
  calc
    _ < 8 * (2 ^ G.nE.size * 2 ^ M.size) :=
      Nat.mul_lt_mul_of_pos_left (total.trans_lt product) (by decide)
    _ = _ := by
      change 8 * (2 ^ G.nE.size * 2 ^ M.size) = 2 ^ (G.nE.size + M.size + 3)
      rw [pow_add, pow_add]
      ring

/-- Includes each path product (take a singleton), each partial sum, and the
reduced rational used when the accumulator is interpreted on its grid. -/
theorem reward_registers {k : ℕ} {c : Fin G.nE → ℕ} {rows part : Counts G}
    (hk : 0 < k) (grid : k ≤ 4) (ok : Feasible G c (interpret k rows))
    (sub : part.Sublist rows) :
    let a := rewardUnits part
    a.size ≤ rewardWidth (G := G) c ∧
      ((a : ℚ) / k).num.natAbs.size ≤ rewardWidth (G := G) c ∧
      ((a : ℚ) / k).den.size ≤ 3 := by
  have edge (e : Fin G.nE) : loadUnits part e ≤ 4 * c e :=
    (sublist_loadUnits_le sub e).trans ((loadUnits_le hk ok e).trans (Nat.mul_le_mul_right _ grid))
  have total := Finset.sum_le_sum (s := Finset.univ) fun e _ => edge e
  rw [← Finset.mul_sum] at total
  have bound : rewardUnits part ≤ 8 * (∑ e, c e) := by
    calc
      _ ≤ 2 * ∑ e, loadUnits part e := reward_le_load part
      _ ≤ 2 * (4 * ∑ e, c e) := Nat.mul_le_mul_left 2 total
      _ = _ := by omega
  have digits := Nat.size_le.mpr (bound.trans_lt (eight_times_capacity (G := G) c))
  obtain ⟨num, den⟩ := reduced_le (rewardUnits part) k hk
  exact ⟨digits, (Nat.size_le_size num).trans digits,
    (Nat.size_le_size (den.trans grid)).trans (Nat.size_le.mpr (by decide) : Nat.size 4 ≤ 3)⟩

/-- For any pinned label its doubled edge lengths are at most four.
This bounds all partial sums of its dual objective by the same width. -/
theorem price_registers (c l : Fin G.nE → ℕ) (lengths : ∀ e, l e ≤ 4)
    (s : Finset (Fin G.nE)) :
    (∑ e ∈ s, c e * l e).size ≤ rewardWidth (G := G) c := by
  have sub : (∑ e ∈ s, c e) ≤ ∑ e, c e :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt _ (eight_times_capacity (G := G) c)
  calc
    _ ≤ ∑ e ∈ s, c e * 4 := Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (lengths e)
    _ = (∑ e ∈ s, c e) * 4 := (Finset.sum_mul ..).symm
    _ ≤ (∑ e, c e) * 4 := Nat.mul_le_mul_right _ sub
    _ ≤ _ := by omega

end Multiflow.DoubleClique.PathBitSize
