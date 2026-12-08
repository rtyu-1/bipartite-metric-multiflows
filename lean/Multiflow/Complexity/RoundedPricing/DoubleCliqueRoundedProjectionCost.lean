import Multiflow.Complexity.Pricing.DoubleCliqueProjectionSearchBits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost
import Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork

/-! Cost of the primal-dual numerical certificates used by the opening search on original
capacities. The sum follows the projection driver's actual visits, including
its terminating query. Mesh metadata is accounted for separately. -/
namespace Multiflow.DoubleClique.RoundedProjectionCost

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing SparseNewton Barrier ProjectionQueryBits
variable {n m : ℕ} {G : Network n m}

private theorem sum_allowance {α : Type*} (xs : List α) (cost : α → ℕ) (bound : ℕ)
    (one : ∀ x ∈ xs, cost x ≤ bound) :
    (xs.map cost).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := one x (List.mem_cons_self)
    have tail := ih (fun y h => one y (List.mem_cons_of_mem _ h))
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm bound] using Nat.add_le_add head tail

/-- Charges for both pricing outputs, taken from the measured report at each
queried capacity vector in the order visited. -/
def certificateOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : ℕ :=
  ((ProjectionSearchBits.sites hn hm c).map fun a =>
    (RoundedPriceCertificate.measuredSolve hn hm (queryAt c a.rays)).ops).sum

/-- Integer instructions for the shared grids in the same list of solves.
The row-count allowance is included once per solve. -/
def meshOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : ℕ :=
  ((ProjectionSearchBits.sites hn hm c).map fun a =>
    let b := queryAt c a.rays
    (RoundedWork.countRows (rows G)).ops + RoundedWork.meshOps G
      (SparseValue.objectiveVector G b) (BoundedQuery.ratio G (BoundedQuery.upper b))).sum

/-- One bound for the initial Newton computation, physical label and every
row multiplier. The scale reconstruction and physical readout allowance are
the same as for the released numerical solver. The additional direction
computed to recover the multipliers is bounded at the rounded endpoint. -/
theorem certificate_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := QueryBudget.graphSize G
    let T := 1+Nat.clog 2 D
    (RoundedPriceCertificate.measuredSolve hn hm b).ops ≤
      100000000000*D^2*(D.sqrt+1)*T^3 + OriginalQueryBudget.multiplierAllowance G + 182*D^2 := by
  let D := QueryBudget.graphSize G
  let T := 1+Nat.clog 2 D
  let p := SparseValue.objectiveVector G b
  let B := BoundedQuery.ratio G (BoundedQuery.upper b)
  let run := RoundedWork.pricePoint G p B
  let scale := BoundedMultipliers.scaleWork (rows G).length B
  let z := BoundedMultipliers.weightsWork G run.value (Newton.scale scale.value p) scale.value
  have core : run.ops ≤ 100000000000*D^2*(D.sqrt+1)*T^3 :=
    RoundedWork.original_query_arithmetic G b legal
  have mass : z.ops ≤ 182*D^2 := BoundedMultipliers.weightsWork_bound G _ _ _
  have release := OriginalQueryBudget.multiplier_query hn hm b legal
  simp only [BoundedMultipliers.solveReport, ← row_count G] at release
  let old := Prepared.pricePoint G p B
  let oldMass := BoundedMultipliers.weightsWork G old.value (Newton.scale scale.value p) scale.value
  change old.ops + 128*D^2 + scale.ops + dim G + oldMass.ops + 6 ≤
    OriginalQueryBudget.multiplierAllowance G at release
  change run.ops + 128*D^2 + scale.ops + dim G + z.ops + 6 ≤
    100000000000*D^2*(D.sqrt+1)*T^3 + OriginalQueryBudget.multiplierAllowance G + 182*D^2
  omega

/-- Both counts use the graph alone, even when the original capacities are
arbitrarily large. Grid-path extraction and sign repair
are outside these counts. -/
theorem original_search (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let D := QueryBudget.graphSize G
    let T := 1 + Nat.clog 2 D
    let answer := RoundedGridReply.original hn hm c
    answer.1.val ∈ Island.minimizers G c ∧
      answer.2.2 + certificateOps hn hm c ≤
        32*(G.nE+1)^4 + (G.nE+1)*(100000000000*D^2*(D.sqrt+1)*T^3 +
          OriginalQueryBudget.multiplierAllowance G + 182*D^2) ∧
      meshOps hn hm c ≤ (G.nE+1)*(200004*D*(D.sqrt+1)*T) := by
  let D := QueryBudget.graphSize G
  let T := 1 + Nat.clog 2 D
  let xs := ProjectionSearchBits.sites hn hm c
  obtain ⟨best,calls,proj⟩ := RoundedGridReply.original_spec hn hm c
  have count : xs.length ≤ G.nE+1 :=
    (ProjectionSearchBits.count_sites hn hm c).le.trans calls
  refine ⟨best, Nat.add_le_add proj ?_, ?_⟩
  · unfold certificateOps
    apply le_trans (sum_allowance _ _ (100000000000*D^2*(D.sqrt+1)*T^3 +
      OriginalQueryBudget.multiplierAllowance G + 182*D^2) ?_)
      (Nat.mul_le_mul_right _ count)
    intro a _
    exact certificate_work hn hm (queryAt c a.rays)
      (queryAt_legal c a.rays a.dimension)
  · unfold meshOps
    apply le_trans (sum_allowance _ _ (200004*D*(D.sqrt+1)*T) ?_)
      (Nat.mul_le_mul_right _ count)
    intro a _
    exact (RoundedWork.original_query_mesh_with_row_count G (queryAt c a.rays)
      (queryAt_legal c a.rays a.dimension)).1

open private Multiflow.DoubleClique.OptimizedPricing.GridPricing.lanes from Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

private theorem physical_budgets (G : Network n m) :
    let D := QueryBudget.graphSize G
    let T := 1+Nat.clog 2 D
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    100000000000*D^2*(D.sqrt+1)*T^3 + OriginalQueryBudget.multiplierAllowance G + 182*D^2
        ≤ 820000000000000*s^3*L^6 ∧
      200004*D*(D.sqrt+1)*T ≤ 25600512*s^3*L^6 := by
  let D := QueryBudget.graphSize G
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let T := 1+Nat.clog 2 D
  have hs : 1≤s := by dsimp [s]; omega
  have hL : 1≤L := by dsimp [L]; omega
  have dim : D ≤ 4*s*L :=
    (Nat.mul_le_mul_right s (Multiflow.DoubleClique.OptimizedPricing.GridPricing.lanes G).1).trans_eq (by ring)
  have coarse : D ≤ 2^3*s^2*1^0 :=
    (Nat.mul_le_mul_right s (Multiflow.DoubleClique.OptimizedPricing.GridPricing.lanes G).2).trans_eq (by ring)
  have logarithm := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial D s 1 3 2 0 coarse
  have logSize : T≤4*L := by dsimp only [T,L]; omega
  have root : D.sqrt+1 ≤ 2*(4*s*L) := by
    have := Nat.sqrt_le_self D
    have : 0 < D := by dsimp [D,QueryBudget.graphSize]; positivity
    omega
  have rootS : s.sqrt+1≤2*s := by have := Nat.sqrt_le_self s; omega
  have core : 100000000000*D^2*(D.sqrt+1)*T^3 ≤ 819200000000000*s^3*L^6 := by
    calc
      _ ≤ 100000000000*(4*s*L)^2*(2*(4*s*L))*(4*L)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)) root)
          (Nat.pow_le_pow_left logSize 3)
      _ = _ := by ring
  have over : OriginalQueryBudget.multiplierAllowance G ≤ 8960000000*s^3*L^6 := by
    change 4480000000*s^2*(s.sqrt+1)*L^4 ≤ _
    calc
      _ ≤ 4480000000*s^2*(2*s)*L^6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ rootS) (Nat.pow_le_pow_right hL (by decide : 4≤6))
      _ = _ := by ring
  have mass : 182*D^2 ≤ 2912*s^3*L^6 := by
    calc
      _ ≤ 182*(4*s*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)
      _ = 2912*s^2*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide : 2≤3)))
        (Nat.pow_le_pow_right hL (by decide : 2≤6))
  constructor
  · change _ ≤ 820000000000000*s^3*L^6
    exact (Nat.add_le_add (Nat.add_le_add core over) mass).trans (by ring_nf; omega)
  · change 200004*D*(D.sqrt+1)*T ≤ _
    calc
      _ ≤ 200004*(4*s*L)*(2*(4*s*L))*(4*L) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ dim) root) logSize
      _ = 25600512*s^2*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide : 2≤3)))
        (Nat.pow_le_pow_right hL (by decide : 3≤6))

theorem certificate_physical (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let s := 1+G.nV+G.nE
    (RoundedPriceCertificate.measuredSolve hn hm b).ops ≤
      820000000000000*s^3*(1+Nat.clog 2 s)^6 :=
  (certificate_work hn hm b legal).trans (physical_budgets G).1

/-- The projection, rounded numerical certificates and shared mesh metadata
over the entire opening price search cost Õ(s⁴) in physical graph size,
uniformly in the capacities and the numbers of terminals. -/
theorem original_physical (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (RoundedGridReply.original hn hm c).2.2 + certificateOps hn hm c + meshOps hn hm c ≤
      821000000000000*s^4*(1+Nat.clog 2 s)^6 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have edge : G.nE+1≤s := by dsimp [s]; omega
  have hL : 1 ≤ L^6 := one_le_pow₀ (by dsimp [L]; omega)
  have proj : 32*(G.nE+1)^4 ≤ 32*s^4*L^6 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left edge 4)).trans
      (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨_,arith,mesh⟩ := original_search hn hm c
  obtain ⟨per,grid⟩ := physical_budgets G
  have total := Nat.add_le_add (arith.trans (Nat.add_le_add proj (Nat.mul_le_mul edge per)))
    (mesh.trans (Nat.mul_le_mul edge grid))
  change _ ≤ 32*s^4*L^6 + s*(820000000000000*s^3*L^6) + s*(25600512*s^3*L^6) at total
  change _ ≤ 821000000000000*s^4*L^6
  exact total.trans (by ring_nf; omega)

end Multiflow.DoubleClique.RoundedProjectionCost
