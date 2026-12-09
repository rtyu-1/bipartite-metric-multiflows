import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchRate

/-! Compare the tariff of the compact frozen children, measured in a common
ambient size, with the budget summed over the actual cone generators. -/
namespace Multiflow.DoubleClique.FrozenBatchRate
open Island

def blockFactor : ℕ := 310000*3*(1200^2*35*12^4)

private theorem compact_rate (D : ℕ) :
    ForkTagPhases.rate (1200*D) ≤ (1200^2*35*12^4)*ForkTagPhases.rate D := by
  have root : (1200*D).sqrt+1≤35*(D.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc
      1200*D ≤ 1225*D := by omega
      _ < 1225*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
      _ = (35*(D.sqrt+1))^2 := by ring
  have logs : 1+Nat.clog 2 (1200*D) ≤ 12*(1+Nat.clog 2 D) := by
    have lg : Nat.clog 2 (1200*D) ≤ 11+Nat.clog 2 D := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide : 1200≤2^11) (Nat.le_pow_clog (by decide) D)
    omega
  unfold ForkTagPhases.rate PersistentCost.query ForkPhaseSchedule.multiplier
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ root)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logs 4))).trans_eq (by ring)

theorem compact_tariff {D : ℕ} (pos : 0<D) :
    310000*(2*D+1)*(PersistentCost.query (1200*D)*ForkPhaseSchedule.multiplier (1200*D)) ≤
      blockFactor*driverBudget D := by
  have base : D*ForkTagPhases.rate D≤driverBudget D :=
    (Nat.mul_le_mul_right _ (show D≤9*D by omega)).trans (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 310000 (show 2*D+1≤3*D by omega)) (compact_rate D)).trans
    ((by unfold blockFactor; ring : 310000*(3*D)*((1200^2*35*12^4)*ForkTagPhases.rate D) =
      blockFactor*(D*ForkTagPhases.rate D)) ▸ Nat.mul_le_mul_left blockFactor base)

end Multiflow.DoubleClique.FrozenBatchRate
