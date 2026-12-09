import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleCost

/-! Every state visited by the compiled measured pricing driver, in its
actual order, including the terminal query. These are exactly the states
used in the original-input bit bounds for projection, selection and Newton
arithmetic. The oracle counter sums precisely the charges on that list. -/
namespace Multiflow.DoubleClique.RoundedOracleVisits

open CapacityRays RawPriceLoop RawPriceProgress ProjectionExecution ProjectionQueryBits OptimizedPricing
open private RawStepWork.round RawStepWork.Round RawStepWork.Round.action RawStepWork.Round.oracleOps
  RawStepWork.Action RawStepWork.Action.done RawStepWork.Action.add RawStepWork.run from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private RawPriceLoop.step RawPriceLoop.Outcome RawPriceLoop.Outcome.done RawPriceLoop.Outcome.add
  RawPriceLoop.rank_le RawPriceLoop.space_lt from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
open private observe from Multiflow.Complexity.Pricing.DoubleCliqueProjectionExecution
open private round_key actionKey stepKey from Multiflow.Complexity.Pricing.DoubleCliqueMeasuredProjection
open private legal_of from Multiflow.Complexity.Pricing.DoubleCliqueProjectionQueryBits

variable {n m : ℕ} {G : Network n m} {H : ℕ}

private def observed (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H) :
    (fuel : ℕ) → (rs : List (Ray G)) → Kept c rs →
      rs.length+fuel ≤ G.nE → G.nE ≤ Module.finrank ℚ (space rs)+fuel → List (Visit G)
  | 0, rs, _, len, budget => [⟨rs,independent_of_budget rs 0 len budget,by omega⟩]
  | j+1, rs, kept, len, budget =>
    let here : Visit G := ⟨rs,independent_of_budget rs (j+1) len budget,by omega⟩
    here :: match RawStepWork.Round.action (RawStepWork.round c H rs kept (by omega)
        (RawPriceProjection.directionWithWork c rs).1 f) with
    | .done _ _ _ => []
    | .add ray fresh next => observed c f j (ray::rs) next (by simp; omega) (by
        have inc := Submodule.finrank_lt_finrank_of_lt (RawPriceLoop.space_lt rs ray fresh)
        omega)

private theorem observed_eq (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H)
    (fuel : ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (len : rs.length+fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs)+fuel) :
    observed c f fuel rs kept len budget =
      observe c H (RawPriceProjection.directionWithWork c) (MeasuredProjection.forget f) fuel rs kept len budget := by
  induction fuel generalizing rs with
  | zero => rfl
  | succ j ih =>
    have eqn := round_key c rs kept (by omega) (RawPriceProjection.directionWithWork c rs).1 f
    rw [observed,observe]
    congr 1
    split <;> rename_i a <;> split <;> rename_i b
    all_goals rw [a,b] at eqn
    all_goals simp [actionKey,stepKey] at eqn
    all_goals subst_vars
    all_goals first | rfl | apply ih

/-- This observer follows the executable metered round and its actual choice
of a new column. It stops on the same test as the production run. -/
def measuredSites (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  observed c (RoundedGridReply.meteredOracle hn hm) G.nE [] (by simp [Kept]) (by simp) (by omega)

theorem sites_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    measuredSites hn hm c = ProjectionSearchBits.sites hn hm c := by
  unfold measuredSites
  rw [observed_eq]
  have f : MeasuredProjection.forget (RoundedGridReply.meteredOracle (G:=G) hn hm) =
      (fun b _ => RoundedGridReply.reply hn hm b) := by
    funext b legal
    unfold MeasuredProjection.forget RoundedGridReply.meteredOracle RoundedGridReply.reply RoundedGridReply.assemble
    rfl
  rw [f]
  rfl

private theorem same_charge (f : RawStepWork.MeteredOracle G H) {b d : Fin G.nE → ℕ}
    (eq : b = d) (hb : ∀ e, b e ≤ limit G.nE H) (hd : ∀ e, d e ≤ limit G.nE H) :
    (f b hb).2 = (f d hd).2 := by cases eq; rfl

private theorem round_cost (c : Fin G.nE → ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (len : rs.length ≤ G.nE) (dir : Direction G c rs) (f : RawStepWork.MeteredOracle G H) :
    RawStepWork.Round.oracleOps (RawStepWork.round c H rs kept len dir f) =
      (f (queryOf c H rs dir) (legal_of c H rs len dir)).2 := by
  cases dir with
  | zero =>
    apply same_charge f
    exact funext (RawStepWork.stationary_spec rs).1
  | move old same u a pos eqn orth unit norm =>
    simp only [RawStepWork.round]
    split
    · contradiction
    · apply same_charge f
      exact funext (RawStepWork.moving_spec old u H).1

private def visitCost (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H) (a : Visit G) :=
  let dir := (RawPriceProjection.directionWithWork c a.rays).1
  (f (queryOf c H a.rays dir) (legal_of c H a.rays a.dimension dir)).2

private theorem sum_cost (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H)
    (fuel : ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (len : rs.length+fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs)+fuel) :
    (RawStepWork.run c H f fuel rs kept len budget).oracleOps =
      ((observed c f fuel rs kept len budget).map (visitCost c f)).sum := by
  induction fuel generalizing rs with
  | zero =>
    rw [RawStepWork.run, observed]
    split
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact round_cost ..
    · rename_i ray fresh next eqn
      have inc := Submodule.finrank_lt_finrank_of_lt (RawPriceLoop.space_lt rs ray fresh)
      have cap := RawPriceLoop.rank_le (ray::rs)
      omega
  | succ j ih =>
    rw [RawStepWork.run, observed]
    dsimp only
    split <;> rename_i h
    · rw [h]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      exact round_cost ..
    · rw [h]
      simp only [List.map_cons,List.sum_cons, ih]
      exact (Nat.add_comm ..).trans (congrArg₂ Nat.add (round_cost ..) rfl)

/-- No unvisited query or second certificate evaluation is used in the
reported oracle charge, including in the final zero-direction branch. -/
theorem oracle_cost_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (RoundedGridReply.measuredOriginal hn hm c).oracleOps =
      ((ProjectionSearchBits.sites hn hm c).map fun a =>
        let q := RoundedGridReply.extraction hn hm (queryAt c a.rays)
        q.certificateOps+q.ops).sum := by
  rw [←sites_eq]
  exact sum_cost c (RoundedGridReply.meteredOracle hn hm) G.nE [] (by simp [Kept]) (by simp) (by omega)

end Multiflow.DoubleClique.RoundedOracleVisits
