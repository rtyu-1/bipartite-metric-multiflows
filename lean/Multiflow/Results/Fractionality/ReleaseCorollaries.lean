import Multiflow.Results.FixedDemands.DoubleCliqueTriangle
import Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! The reduction for the six prescribed demands in the paper. A single
metric optimum on the six private stems determines the answer. For a
feasible instance, directed bottleneck decomposition preserves the grid
of the routing and bounds the number of original paths. -/

namespace Multiflow.AlgorithmArithmetic.Repack
open AlgorithmFlow
open private count_div count_load from Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack

/-- Combine the routes commodity by commodity and decompose the six directed
flows on the same original edges. This works for every positive denominator. -/
theorem bounded_grid_stock {G : Instance} {k : ℕ} (hk : 0 < k)
    (F : NatStock G) (amount : ∀ j, F.amount j = k * G.demand j)
    (cap : ∀ e, F.load e ≤ k * G.capacity e) :
    ∃ P : NatStock G, (∀ j, P.amount j = k * G.demand j) ∧
      (∀ e, P.load e ≤ k * G.capacity e) ∧ P.length ≤ 12 * G.nE := by
  let point : ArcPoint G := {
    denominator := k
    positive := hk
    numerator := count F
    balance := fun j v => by rw [count_div, amount]
    capacity := fun e => (count_load F e).le.trans (cap e) }
  exact ⟨scaled G point, all_amount G point, all_load G point,
    by simpa only [stock, List.length_map] using stock_length G point⟩

end Multiflow.AlgorithmArithmetic.Repack

namespace Multiflow.DoubleClique.Triangle
open private metric_candidate from Multiflow.Results.FixedDemands.DoubleCliqueTriangle

/-- The paper's single comparison for any optimal solution of the augmented
metric instance. The older `Gamma` objective uses twice the metric reward. -/
theorem fixed_feasible_iff_metric_optimum (G : Instance)
    (F : Stock (network (Stems.attach G))) (opt : Optimal _ (Stems.attach G).capacity F) :
    G.FractionallyFeasible ↔
      Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) ≤ 2 * value F := by
  constructor
  · intro feasible
    obtain ⟨H, valid, score⟩ := metric_candidate feasible
    rw [score]
    exact mul_le_mul_of_nonneg_left (opt.2 H valid) (by norm_num)
  · intro hit
    obtain ⟨Q, valid, score⟩ := real_free_stock F
      (fun e => ((Stems.attach G).capacity e : ℝ)) opt.1.1 opt.1.2
    rw [← score] at hit
    exact (Gamma.fixed_iff_stem_score G).2 ⟨Q, valid,
      le_antisymm (Gamma.objective_le_prescribedTarget (Gamma.privateStem_caps G) Q valid) hit⟩

/-- Decide using only natural demands and the numerators already returned
by the augmented solver. -/
def fixedCheck (G : Instance) (k : ℕ)
    (rows : GeneratorAssembly.Counts (network (Stems.attach G))) : Bool :=
  decide ((4 * (Commodity.all.map G.demand).sum) * k ≤ 2 * RawPaths.rewardUnits rows)

theorem fixedCheck_iff (G : Instance) {k : ℕ} (hk : 0 < k)
    (rows : GeneratorAssembly.Counts (network (Stems.attach G)))
    (opt : Optimal _ (Stems.attach G).capacity (GeneratorAssembly.interpret k rows)) :
    fixedCheck G k rows = true ↔ G.FractionallyFeasible := by
  have positive : 0 < (k : ℝ) := by exact_mod_cast hk
  have target : Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) =
      ((4 * (Commodity.all.map G.demand).sum : ℕ) : ℝ) := by
    simp [Gamma.prescribedTarget, Commodity.all]
  rw [fixedCheck, decide_eq_true_eq, fixed_feasible_iff_metric_optimum G _ opt,
    RawPaths.value_interpret, ← mul_div_assoc, le_div_iff₀ positive, target]
  constructor <;> intro h <;> exact_mod_cast h

/-- On a successful comparison, the grid of this same optimal stock suffices
for all six prescribed quotas on at most twelve original paths per edge. -/
theorem fixed_short_of_metric {G : Instance} {k : ℕ} (hk : 0 < k)
    (F : Stock (network (Stems.attach G))) (opt : Optimal _ (Stems.attach G).capacity F)
    (grid : OnGrid k F)
    (hit : Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) ≤ 2 * value F) :
    ∃ P : NatStock G, (∀ j, P.amount j = k * G.demand j) ∧
      (∀ e, P.load e ≤ k * G.capacity e) ∧ P.length ≤ 12 * G.nE := by
  have feasible := (fixed_feasible_iff_metric_optimum G F opt).2 hit
  obtain ⟨R, amounts, caps⟩ := fixedGrid_of_metric (k := k) feasible ⟨F, opt, grid⟩
  exact AlgorithmArithmetic.Repack.bounded_grid_stock hk R amounts caps

end Multiflow.DoubleClique.Triangle
