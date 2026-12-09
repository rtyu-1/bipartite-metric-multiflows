import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkDual
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkWork

/-! Bound expanded local rows and the measured open-chain traversal in
terms of the number of edges of the normalized parent. Each unit record
pays at least one unit in the all-ones edge metric through its two arms. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open CutParity CutParity.Recovery LocalStocks PortGeometry
open private good complete from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private record_fee_sum from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkDual

variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) (nd : NoSleeves.NoDirect B.c)
include index atom sat nd

theorem expanded_rows_capacity : a ≤ 2 * ∑ e, B.c e := by
  classical
  let sleeve := pricedSleeve B.c
  have arm_le {U} (u : Arm B.G U) : (1/2 : ℝ) ≤ armFee sleeve (fun _ => 1) u := by
    cases mark : sleeve u.edge <;> norm_num [armFee,mark]
  have row (r : D.Record) : (1 : ℝ) ≤ D.recordFee sleeve (fun _ => 1) r := by
    let P := D.islandSegment r
    simp only [recordFee,Nat.cast_one]
    change 1 ≤ (P.core.original.price (fun _ => 1) : ℝ) +
      armFee sleeve (fun _ => 1) P.first + armFee sleeve (fun _ => 1) P.last
    linarith [arm_le P.first,arm_le P.last, Nat.cast_nonneg (α := ℝ) (P.core.original.price (fun _ => 1))]
  have unit (r : D.Record) : D.recordFee sleeve (fun _ => 1) r =
      ∑ e : Fin B.G.nE, D.recordFee sleeve (fun f => if f=e then 1 else 0) r := by
    simpa using record_fee_sum D r sleeve (fun _ => 1)
  have cap (e : Fin B.G.nE) : (∑ r : D.Record, D.recordFee sleeve (fun f => if f=e then 1 else 0) r) ≤
      2 * (B.c e : ℝ) := by
    have h := (D.physical_budget sat (good B) (complete B) nd e).1
    rw [D.physicalBill_records (good B)] at h
    have mass (r : D.Record) : D.recordMass r = 1/2 := atom r
    simp only [mass,← Finset.mul_sum] at h
    linarith
  have bound : (a : ℝ) ≤ 2 * ∑ e, (B.c e : ℝ) := calc
    _ = ∑ i : Fin a, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin a, D.recordFee sleeve (fun _ => 1) (index i) := Finset.sum_le_sum fun i _ => row _
    _ = ∑ e : Fin B.G.nE, ∑ r : D.Record, D.recordFee sleeve (fun f => if f=e then 1 else 0) r := by
      rw [index.sum_comp]; simp_rw [unit]; rw [Finset.sum_comm]
    _ ≤ ∑ e, 2 * (B.c e : ℝ) := Finset.sum_le_sum fun e _ => cap e
    _ = _ := (Finset.mul_sum ..).symm
  exact_mod_cast bound

/-- Both orientations together visit at most four local atoms per physical
edge, counting repeated starts exactly as they occur in the reader. -/
theorem physical_visits_le :
    (physicalInput B D index).runAllCounted.2 ≤ 4 * B.G.nE := by
  have size := expanded_rows_capacity B D index atom sat nd
  simp only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at size
  have visits := (physicalInput B D index).runAllCounted_visits
  omega

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
