import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates

/-! Height of the actual parity-chart encoding on bounded physical columns.
Each pivot changes one coordinate by halving a signed sum of the entries. -/
namespace Multiflow.DoubleClique.CapacityRays
open Matrix Finset
open private coeff other divide step ChartFor ChartFor.encode ChartFor.E buildChart from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates
variable {d : ℕ}

private theorem divide_height (a : Fin d → ℤ) (p : Fin d) (y : Fin d → ℤ) (H : ℕ)
    (small : ∀ i, |y i| ≤ (H:ℤ)) (i : Fin d) : |divide a p y i| ≤ ((d+1)*H:ℕ) := by
  have tail : |other a p y| ≤ (d:ℤ)*H := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase p,(H:ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        have unit : |coeff a p j| ≤ 1 := by
          unfold coeff
          split
          · exact (abs_one (α:=ℤ)).le
          · rw [abs_of_nonneg (Int.emod_nonneg _ (by decide))]; omega
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right unit (abs_nonneg _)).trans ((one_mul _).le.trans (small j))
      _ ≤ (d:ℤ)*H := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.univ.erase p).card ≤ d by simpa using Finset.card_le_univ (Finset.univ.erase p))) (Int.natCast_nonneg _)
  have hp := abs_le.mp (small p)
  have ht := abs_le.mp tail
  have max : 0≤(d:ℤ)*H := by positivity
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  by_cases pivot : i=p
  · subst i
    rw [divide,Function.update_self,abs_le]
    constructor <;> omega
  · rw [divide,Function.update_of_ne pivot]
    exact (small i).trans (by omega)

private theorem encoded (rs : List (Fin d → ℤ)) (x : Fin d → ℤ) (H : ℕ)
    (small : ∀ i, |x i| ≤ (H:ℤ)) (i : Fin d) :
    |ChartFor.encode (buildChart rs) x i| ≤ (H*(d+1)^rs.length:ℕ) := by
  induction rs generalizing i with
  | nil => simpa [buildChart] using small i
  | cons a rs ih =>
    let C := buildChart rs
    let B := H*(d+1)^rs.length
    have all (k : Fin d) : |ChartFor.encode C x k|≤(B:ℤ) := by
      exact ih k
    have grow : B ≤ H*(d+1)^(a::rs).length := by
      simp only [List.length_cons,pow_succ,←Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    unfold buildChart
    dsimp only
    split
    · exact (all i).trans (by exact_mod_cast grow)
    · rename_i p _
      have lim := divide_height (a ᵥ* ChartFor.E C) p (ChartFor.encode C x) B all i
      simpa only [B,List.length_cons,pow_succ,←Nat.mul_assoc,Nat.mul_comm (d+1)] using lim

theorem parityChart_encode_height {n m : ℕ} (G : Network n m) (x : Fin G.nE → ℤ) (H : ℕ)
    (small : ∀ i, |x i| ≤ (H:ℤ)) (i : Fin G.nE) :
    |(parityChart G).encode x i| ≤ (H*(G.nE+1)^G.nV:ℕ) := by
  let vs := (List.finRange G.nV).filter fun v => decide (∀ t, v ≠ G.terminal t)
  apply (encoded (vs.map (incidence G)) x H small i).trans
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.zero_lt_succ _)
  rw [List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

end Multiflow.DoubleClique.CapacityRays
