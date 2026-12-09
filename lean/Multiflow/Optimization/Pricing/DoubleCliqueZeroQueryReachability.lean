import Multiflow.Complexity.Pricing.DoubleCliqueNewtonBitObstruction
import Multiflow.Optimization.Pricing.DoubleCliqueZeroPricingQuery
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend

/-! The zero-capacity input of the published rational optimizer performs
a single concrete pricing call. Its returned physical label is read from the
Newton point, and its rank-search charge includes that point computation. -/
namespace Multiflow.DoubleClique.ZeroPricingQuery

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing OptimizedPricing.SparseNewton
open OptimizedPricing.SparseNewton.Barrier OptimizedPricing.SparseNewton.Barrier.Schedule
open OptimizedPricing.SparseValue

variable {n m : ℕ}

/-- The label read by the original pricing routine and the measured LP
work are both from the same prepared point of the actual bounded oracle. -/
theorem zero_query_used_by_original (G : Network n m) (hn : 0<n) (hm : 0<m) :
    let c := fun _ : Fin G.nE => 0
    let z := Vector.replicate (dim G) (0:ℚ)
    let pt := Prepared.pricePoint G z 256
    let p := OriginalPrimalPricing.prices hn hm c
    p.calls = 1 ∧
      (∃ feasible : ∀ r ∈ rows G, 0 ≤ slack r pt.value,
        p.label.val = (readPrices pt.value feasible).witness hn hm c) ∧
      pt.ops ≤ p.oracleOps := by
  let c := fun _ : Fin G.nE => 0
  let z := Vector.replicate (dim G) (0:ℚ)
  let p := OriginalPrimalPricing.prices hn hm c
  let a := GridPricing.solve hn hm c
  let b := BoundedMultipliers.solveReport hn hm c
  let obj := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let pt := Prepared.pricePoint G obj B
  have oz : obj = z := objective_zero G
  have bz : B = 256 := ratio_zero G
  have price := zero_price_calls_oracle G (PhysicalPricing.allowance G) (OriginalPrimalPricing.oracle hn hm)
  change p.calls = 1 ∧ p.label.val = a.assembled.reply.label ∧
      p.oracleOps = GridExactFlow.pricingCharge a at price
  have label : a.assembled.reply.label = b.value.label := rfl
  have eqLp : a.lpOps = b.ops := rfl
  have lp : pt.ops ≤ b.ops := by
    change pt.ops ≤ pt.ops + _ + _ + _ + _ + 6
    omega
  have raw : pt.ops ≤ p.oracleOps := by
    rw [price.2.2,GridExactFlow.pricingCharge]
    have bound := lp.trans_eq eqLp.symm
    omega
  have feas : ∀ r ∈ rows G, 0 ≤ slack r pt.value := by
    have budget : Newton.Schedule.budget obj ≤ (B:ℚ) := by
      rw [oz,bz]
      simp [Newton.Schedule.budget,Newton.Schedule.squared,pairing,z]
    have eq := Prepared.pricePoint_value G obj B
    change ∀ r ∈ rows G, 0 ≤ slack r (Prepared.pricePoint G obj B).value
    rw [eq]
    exact fun r hr => ((pricePoint_gap G obj B budget).1 r hr).le
  have lr : b.value.label = (readPrices pt.value feas).witness hn hm c := rfl
  change p.calls = 1 ∧ (∃ feasible : ∀ r ∈ rows G, 0 ≤ slack r (Prepared.pricePoint G z 256).value,
    p.label.val = (readPrices (Prepared.pricePoint G z 256).value feasible).witness hn hm c) ∧
    (Prepared.pricePoint G z 256).ops ≤ p.oracleOps
  rw [←oz,←bz]
  exact ⟨price.1,⟨feas,price.2.1.trans (label.trans lr)⟩,raw⟩

/-- The certified rank-search work on the original zero capacity vector
contains the full LP charge in addition to projection and other work. -/
theorem zero_query_in_rank_cost (G : Network n m) (hn : 0<n) (hm : 0<m) :
    let c := fun _ : Fin G.nE => 0
    let z := Vector.replicate (dim G) (0:ℚ)
    let r := StrongOriginalBackend.solveCertified hn hm c
    (Prepared.pricePoint G z 256).ops ≤ r.rankOps ∧ r.rankOps ≤ r.ops := by
  dsimp only
  let c := fun _ : Fin G.nE => 0
  let p := OriginalPrimalPricing.prices hn hm c
  let r := StrongOriginalBackend.solveCertified hn hm c
  have rank : r.rankOps = p.oracleOps+p.projectionOps+p.stepOps := rfl
  have low := (zero_query_used_by_original G hn hm).2.2
  change (Prepared.pricePoint G _ _).ops ≤ p.oracleOps at low
  change _ ≤ r.rankOps ∧ r.rankOps ≤ _
  constructor
  · rw [rank]; omega
  · change r.rankOps ≤ r.rankOps+r.setupOps+r.compactOps
    omega

/-- The point with the large edge denominator occurs in the one pricing
call of the original rank search. That call returns the label read from
this point, and its point-computation charge appears in the solver report. -/
theorem original_pricing_no_polynomial_denominator (C d : ℕ) :
    ∃ j : ℕ, let G := ExactNewtonDenominator.witnessGraph (j^2)
             let e := ExactNewtonDenominator.witnessEdge (j^2)
             let c := fun _ : Fin G.nE => 0
             let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
             let p := OriginalPrimalPricing.prices (by decide : 0<3) (by decide : 0<3) c
             let r := StrongOriginalBackend.solveCertified (by decide : 0<3) (by decide : 0<3) c
             C*(1+G.nV+G.nE)^d < (length G pt.value e).den.size ∧
               p.calls = 1 ∧
               (∃ feasible : ∀ row ∈ rows G, 0 ≤ slack row pt.value,
                 p.label.val = (readPrices pt.value feasible).witness (by decide) (by decide) c) ∧
               pt.ops ≤ r.rankOps := by
  obtain ⟨j, bits⟩ := ExactNewtonDenominator.no_polynomial_denominator C d
  let G := ExactNewtonDenominator.witnessGraph (j^2)
  have used := zero_query_used_by_original G (by decide) (by decide)
  have charged := zero_query_in_rank_cost G (by decide) (by decide)
  exact ⟨j,bits,used.1,used.2.1,charged.1⟩

end Multiflow.DoubleClique.ZeroPricingQuery
