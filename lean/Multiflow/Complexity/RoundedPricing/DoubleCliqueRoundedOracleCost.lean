import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedProjectionCost

/-! End-to-end arithmetic accounting for finding an optimal edge label at
arbitrary original capacities. The public projection runs the metered driver:
it builds the query, computes the rounded numerical certificate, recovers
physical paths, and scans the returned columns before deciding whether to
continue. Subsequent flow recovery from the chosen label is a separate stage. -/
namespace Multiflow.DoubleClique.RoundedOracleCost

open OptimizedPricing SparseNewton GridExtractionCharge Island
open private GridPricing.lanes GridPricing.assembly_bound from Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
open private PhysicalPricing.extraction_bound from Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing
variable {n m : ℕ} {G : Network n m}

/-- All work on the physical grid after the rounded multipliers have been
computed. The input to the grid is a bounded query, even when the original
capacities themselves are arbitrarily large. -/
theorem extraction_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let s := 1+G.nV+G.nE
    (RoundedGridReply.extraction hn hm b).ops ≤ 3000*s^3*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have hs : 0<s := by dsimp [s]; omega
  have hL : 0<L := by dsimp [L]; omega
  have kl : k n m ≤ 4*L := (Nat.le_add_left ..).trans (GridPricing.lanes G).1
  have term := QueryBudget.terminal_count G
  have h1 : n≤s := by dsimp [s]; omega
  have h2 : m≤s := by dsimp [s]; omega
  have h3 : G.nE≤s := by dsimp [s]; omega
  have grid : 21+n+m+G.nE+4*(34*L)+k n m*G.nE*(3*(34*L)+4) ≤ 1000*s^3*L^4 := by
    calc
      _ ≤ 21+s+s+s+4*(34*L)+(4*L)*s*(3*(34*L)+4) := by gcongr
      _ ≤ _ := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
        rw [hx,hy]
        simp only [Nat.succ_eq_add_one]
        ring_nf
        omega
  have aux : k n m*(64*s^2) ≤ 256*s^2*L := (Nat.mul_le_mul_right _ kl).trans_eq (by ring)
  have scale : L ≤ L^4 := by simpa using Nat.pow_le_pow_right hL (show 1 ≤ 4 by decide)
  have pow : s^2 ≤ s^3 := Nat.pow_le_pow_right hs (by decide)
  have a := PhysicalPricing.extraction_bound G
  change 100*QueryBudget.graphSize G + k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) ≤ 1000*s^3*L at a
  have bnd := GridPricing.assembly_bound G
  change _ ≤ 25*s^3*L at bnd
  have peel := GridPeelWork.peelAllowance_bound G
  change _ ≤ 16*s^3*L at peel
  have grow := Nat.mul_le_mul_left (s^3) scale
  have grow2 := Nat.mul_le_mul pow scale
  apply ((RoundedGridReply.extraction hn hm b).work.trans (bounded_width b legal)).trans
  change allowance G (34*L) ≤ 3000*s^3*L^4
  dsimp only [allowance]
  change k n m * (64*(1+G.nV+G.nE)^2) ≤ 256*s^2*L at aux
  nlinarith only [grid,a,bnd,peel,aux,grow,grow2,Nat.zero_le (s^3*L^4)]

/-- Ledger of the single opening solve. The grid-precision integer operations
are accounted separately from the oracle, projection and rank-step charges emitted
by the same search. -/
theorem original_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let r := RoundedGridReply.measuredOriginal hn hm c
    let s := 1+G.nV+G.nE
    (r.label,r.calls,r.projectionOps) = RoundedGridReply.original hn hm c ∧
      r.label.val ∈ minimizers G c ∧
      r.oracleOps+r.projectionOps+r.stepOps+RoundedProjectionCost.meshOps hn hm c ≤
        2000000000000000*s^4*(1+Nat.clog 2 s)^6 := by
  let r := RoundedGridReply.measuredOriginal hn hm c
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have hL : 0<L := by dsimp [L]; omega
  have grow : L^4 ≤ L^6 := Nat.pow_le_pow_right hL (by decide)
  have loc (b : Fin G.nE → ℕ) (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
      (RoundedGridReply.meteredOracle hn hm b legal).2 ≤ 821000000000000*s^3*L^6 := by
    let x := RoundedGridReply.extraction hn hm b
    change x.certificateOps+x.ops ≤ _
    rw [x.certificate_eq]
    have left := RoundedProjectionCost.certificate_physical hn hm b legal
    have right := extraction_work hn hm b legal
    change _ ≤ 820000000000000*s^3*L^6 at left
    change _ ≤ 3000*s^3*L^4 at right
    exact (Nat.add_le_add left (right.trans (Nat.mul_le_mul_left _ grow))).trans (by ring_nf; omega)
  have edges : G.nE+1 ≤ s := by dsimp [s]; omega
  have count : r.calls ≤ s := r.calls_le.trans edges
  have spent := (r.oracle_le _ loc).trans (Nat.mul_le_mul_right _ count)
  have steps := RawStepWork.solve_step_bound c (RoundedGridReply.meteredOracle hn hm)
  change r.stepOps ≤ 500*s^4*L at steps
  have both := RoundedProjectionCost.original_physical hn hm c
  have eqn := RoundedGridReply.measured_view hn hm c
  have proj : (RoundedGridReply.original hn hm c).2.2 = r.projectionOps :=
    (congrArg (fun z => z.2.2) eqn).symm
  rw [proj] at both
  change r.projectionOps + _ + RoundedProjectionCost.meshOps hn hm c ≤ 821000000000000*s^4*L^6 at both
  have extra : L ≤ L^6 := by simpa using Nat.pow_le_pow_right hL (by decide : 1 ≤ 6)
  refine ⟨eqn,r.label.property,?_⟩
  change r.oracleOps+r.projectionOps+r.stepOps+RoundedProjectionCost.meshOps hn hm c ≤ 2000000000000000*s^4*L^6
  nlinarith only [spent,both,steps,Nat.mul_le_mul_left (s^4) extra,
    Nat.zero_le (RoundedProjectionCost.certificateOps hn hm c),Nat.zero_le (s^4*L^6)]

end Multiflow.DoubleClique.RoundedOracleCost
