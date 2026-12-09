import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleCost

/-! Charge mesh construction on each actual bounded price query, alongside
its numerical certificate and physical extraction. The rank search returns
its own complete arithmetic report after a single traversal. -/
namespace Multiflow.DoubleClique.RoundedPriceLedger

open OptimizedPricing SparseNewton Barrier
open private physical_budgets from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedProjectionCost
variable {n m : ℕ} {G : Network n m}

def oracle (hn : 0<n) (hm : 0<m) : RawStepWork.MeteredOracle G (PhysicalPricing.allowance G) :=
  fun b _ =>
    let x := RoundedGridReply.extraction hn hm b
    let grid := (RoundedWork.countRows (rows G)).ops + RoundedWork.meshOps G
      (SparseValue.objectiveVector G b) (BoundedQuery.ratio G (BoundedQuery.upper b))
    (x.answer, x.certificateOps+x.ops+grid)

def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawStepWork.solve c (PhysicalPricing.allowance G) (oracle hn hm)

theorem view (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let r := solve hn hm c
    (r.label,r.calls,r.projectionOps)=RoundedGridReply.original hn hm c := by
  have eq : MeasuredProjection.forget (oracle (G:=G) hn hm) = fun b _ => RoundedGridReply.reply hn hm b := by
    funext b legal
    unfold MeasuredProjection.forget oracle RoundedGridReply.reply RoundedGridReply.assemble
    rfl
  have observed := MeasuredProjection.solve_eq c (oracle hn hm)
  rw [eq] at observed
  exact observed

theorem work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    let r := solve hn hm c
    r.oracleOps+r.projectionOps+r.stepOps ≤ 2000000000000000*s^4*(1+Nat.clog 2 s)^6 := by
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  let r := solve hn hm c
  have e : G.nE+1≤s := by dsimp [s]; omega
  have count := r.calls_le.trans e
  have lp : 0<l := by dsimp [l]; omega
  have grow : l^4≤l^6 := Nat.pow_le_pow_right lp (by decide)
  have loc (b : Fin G.nE → ℕ) (legal : ∀ i, b i≤RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
      (oracle hn hm b legal).2 ≤ 821000000000000*s^3*l^6 := by
    let x := RoundedGridReply.extraction hn hm b
    change x.certificateOps+x.ops+_ ≤ _
    rw [x.certificate_eq]
    have a := RoundedProjectionCost.certificate_physical hn hm b legal
    have z := RoundedOracleCost.extraction_work hn hm b legal
    have g := (RoundedWork.original_query_mesh_with_row_count G b legal).1.trans (physical_budgets G).2
    change _ ≤ 820000000000000*s^3*l^6 at a
    change x.ops ≤ 3000*s^3*l^4 at z
    change _ ≤ 25600512*s^3*l^6 at g
    nlinarith only [a,z,g,Nat.mul_le_mul_left (s^3) grow]
  have oracleFee := (r.oracle_le _ loc).trans (Nat.mul_le_mul_right _ count)
  have proj := r.projection_le.trans (Nat.mul_le_mul count (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left e 3)))
  have step := RawStepWork.solve_step_bound c (oracle hn hm)
  change r.stepOps ≤ 500*s^4*l at step
  have one : s^4 ≤ s^4*l^6 := Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)
  have more : l≤l^6 := by simpa only [pow_one] using Nat.pow_le_pow_right lp (by decide : 1≤6)
  change r.oracleOps+r.projectionOps+r.stepOps ≤ 2000000000000000*s^4*l^6
  nlinarith only [oracleFee,proj,step,one,Nat.mul_le_mul_left (s^4) more]

end Multiflow.DoubleClique.RoundedPriceLedger
