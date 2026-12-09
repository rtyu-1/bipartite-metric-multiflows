import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReady

/-! An atomic local row has mass one half. Summing its two arm fees and
interior cost over the physical records gives twice the unscaled dual
cost of the original input. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry Sewing
open private good complete from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing

variable {n m a : ℕ} {G : Network n m}

private theorem walk_fee_sum {u v} (w : Walk G u v) (fee : Fin G.nE → ℕ) :
    (w.price fee : ℝ) = ∑ e, (fee e : ℝ) * w.price (fun d => if d = e then 1 else 0) := by
  classical
  induction w with
  | nil => simp [Walk.price]
  | cons d _ w ih =>
    simp only [Walk.price,Nat.cast_add,mul_add,Finset.sum_add_distrib,← ih]
    simp [apply_ite Nat.cast]

private theorem arm_fee_sum {U : Finset (Fin G.nV)} (arm : Arm G U) (sleeve : Fin G.nE → Bool)
    (fee : Fin G.nE → ℕ) :
    armFee sleeve (fun d => (fee d : ℝ)) arm =
      ∑ e, (fee e : ℝ) * armFee sleeve (fun d => ((if d = e then 1 else 0 : ℕ) : ℝ)) arm := by
  classical
  simp only [armFee,← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp [apply_ite Nat.cast]

private theorem record_fee_sum {c : Fin G.nE → ℕ} (D : LocalStocks G c) (r : D.Record)
    (sleeve : Fin G.nE → Bool) (fee : Fin G.nE → ℕ) :
    D.recordFee sleeve fee r =
      ∑ e, (fee e : ℝ) * D.recordFee sleeve (fun d => if d = e then 1 else 0) r := by
  classical
  unfold recordFee
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← walk_fee_sum,← arm_fee_sum,← arm_fee_sum]

variable (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)

/-- The total fee charged to the enumerated local atoms depends only on
the parent capacities and the common dual price. -/
theorem physical_fee_dual (atom : D.Atomic)
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) (nd : NoSleeves.NoDirect B.c) :
    (∑ i : Fin a, D.recordFee (pricedSleeve B.c) (cutLength B.c) (index i)) =
      2 * dualCost B.G B.c (fun e => (cutLength B.c e : ℝ)) := by
  classical
  let l := cutLength B.c
  let sleeve := pricedSleeve B.c
  have masses (r : D.Record) : D.recordMass r = 1/2 := atom r
  have perEdge (e : Fin B.G.nE) :
      (l e : ℝ) * (∑ r : D.Record, D.recordFee sleeve (fun d => if d=e then 1 else 0) r) =
      2 * ((B.c e : ℝ) * l e) := by
    by_cases pos : 0 < l e
    · have full := (D.physical_budget sat (good B) (complete B) nd e).2 pos
      rw [D.physicalBill_records (good B),show (∑ r : D.Record, D.recordMass r *
          D.recordFee sleeve (fun d => if d=e then 1 else 0) r) =
          (1/2 : ℝ) * ∑ r : D.Record, D.recordFee sleeve (fun d => if d=e then 1 else 0) r by
            simp only [masses,Finset.mul_sum]] at full
      linear_combination (2 * (l e : ℝ)) * full
    · simp [Nat.eq_zero_of_not_pos pos]
  change (∑ i, D.recordFee sleeve l (index i)) = _
  rw [index.sum_comp]
  calc
    _ = ∑ r : D.Record, ∑ e, (l e : ℝ) * D.recordFee sleeve (fun d => if d = e then 1 else 0) r :=
      Finset.sum_congr rfl (fun r _ => record_fee_sum D r sleeve l)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,perEdge]
      rw [dualCost,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => congrArg (2 * ·) (mul_comm _ _))

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
