import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueMultiplierWork

/-! The capacities asked for by the original-price rank loop are bounded
solely by the physical graph and its coordinate dimension. This removes
the capacity logarithm from every bounded numerical solve, even when the
original input capacities are arbitrarily large. -/
namespace Multiflow.DoubleClique.OriginalQueryBudget
open OptimizedPricing SparseNewton QueryBudget
variable {n m : ℕ} {G : Network n m}

/-- Each of k coordinate subproblems contributes at most E+V paths. -/
def rowBudget (G : Network n m) := k n m * (G.nE+G.nV) + G.nE

theorem rowBudget_le (G : Network n m) : rowBudget G ≤ graphSize G := by
  dsimp [rowBudget,graphSize]
  nlinarith

private theorem limit_mono {e h d : ℕ} (he : e ≤ d) (hh : h ≤ d) :
    RawPriceLoop.limit e h ≤ RawPriceLoop.limit d d := by
  unfold RawPriceLoop.limit RawPriceProgress.penalty RawPriceProgress.radius RawPriceProgress.threshold
  gcongr

/-- U+1 fits in 2^9 D^5, including the last query on the aggregate of
the retained columns. H can be any smaller row allowance. -/
theorem limit_polynomial (G : Network n m) {H U : ℕ} (rows : H ≤ graphSize G)
    (query : U ≤ RawPriceLoop.limit G.nE H) : U+1 ≤ 2^9*(graphSize G)^5 := by
  let D := graphSize G
  have edges : G.nE ≤ D := by dsimp [D,graphSize]; nlinarith
  have pos : 0 < D := by dsimp [D,graphSize]; positivity
  have numeric (x : ℕ) : RawPriceLoop.limit (x+1) (x+1) + 1 ≤ 2^9*(x+1)^5 := by
    unfold RawPriceLoop.limit RawPriceProgress.penalty RawPriceProgress.radius RawPriceProgress.threshold
    ring_nf
    omega
  obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h := Nat.add_le_add_right (query.trans (limit_mono edges rows)) 1
  apply h.trans
  change RawPriceLoop.limit D D + 1 ≤ 2^9*D^5
  rw [hx]
  exact numeric x

theorem original_log (G : Network n m) {H U : ℕ} (rows : H ≤ graphSize G)
    (query : U ≤ RawPriceLoop.limit G.nE H) :
    logFactor (graphSize G) U ≤ 10*(1+Nat.clog 2 (graphSize G)) := by
  have h := logFactor_polynomial (limit_polynomial G rows query)
  omega

/-- Apply the physical dimension estimate once, at zero capacity, then
pay a factor ten for the entire allowed range of query capacities. -/
theorem original_shape (G : Network n m) {H U : ℕ} (rows : H ≤ graphSize G)
    (query : U ≤ RawPriceLoop.limit G.nE H) :
    let s := 1+G.nV+G.nE
    (graphSize G)^2*((graphSize G).sqrt+1)*logFactor (graphSize G) U ≤
      3200*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  let D := graphSize G
  let s := 1+G.nV+G.nE
  have log : logFactor D U ≤ 10*logFactor D 0 := by
    simpa [D,logFactor] using original_log G rows query
  have shape := physical_shape G (U:=0) (Nat.zero_le _)
  change D^2*(D.sqrt+1)*logFactor D 0 ≤ 320*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 at shape
  calc
    _ ≤ D^2*(D.sqrt+1)*(10*logFactor D 0) := Nat.mul_le_mul_left _ log
    _ = 10*(D^2*(D.sqrt+1)*logFactor D 0) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 10 shape).trans_eq (by ring)

theorem scalar_query (hn : 0 < n) (hm : 0 < m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (rowBudget G)) :
    let s := 1+G.nV+G.nE
    (BoundedQuery.scalarReport hn hm b).ops ≤ 12800000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  have cap := BoundedQuery.upper_le b _ legal
  have shape := Nat.mul_le_mul_left 4000000 (original_shape G (rowBudget_le G) cap)
  dsimp only at shape ⊢
  exact (BoundedQuery.scalarReport_bound hn hm b).trans (by simpa only [← Nat.mul_assoc] using shape)

/-- The minimizing physical label and the full multiplier vector come from
one measured LP solve. This allowance is sufficient for every bounded call. -/
def multiplierAllowance (G : Network n m) : ℕ :=
  let s := 1+G.nV+G.nE
  4480000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4

theorem multiplier_query (hn : 0 < n) (hm : 0 < m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (rowBudget G)) :
    (BoundedMultipliers.solveReport hn hm b).ops ≤ multiplierAllowance G := by
  have cap := BoundedQuery.upper_le b _ legal
  have shape := Nat.mul_le_mul_left 1400000 (original_shape G (rowBudget_le G) cap)
  exact (BoundedMultipliers.solveReport_bound hn hm b).trans
    (by simpa only [multiplierAllowance,← Nat.mul_assoc] using shape)

/-- Charge one uniform multiplier-query allowance to each call counted by
the rank loop (including its terminating call). This measures only the LP
and its numerical readout, before physical path decomposition. -/
theorem original_calls (c : Fin G.nE → ℕ)
    (project : ∀ rs, RawPriceLoop.Direction G c rs × ℕ)
    (bounded : RawPriceLoop.Oracle G (rowBudget G)) :
    let s := 1+G.nV+G.nE
    (RawPriceLoop.solveMeasured c (rowBudget G) project bounded).2.1 * multiplierAllowance G ≤
      4480000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  have calls := RawPriceLoop.solveMeasured_calls c (rowBudget G) project bounded
  have edge : G.nE + 1 ≤ s := by dsimp [s]; omega
  exact (Nat.mul_le_mul_right (multiplierAllowance G) (calls.trans edge)).trans_eq
    (by dsimp [s,multiplierAllowance]; ring)

end Multiflow.DoubleClique.OriginalQueryBudget
