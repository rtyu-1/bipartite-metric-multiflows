import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork

/-! The metered heavy-column driver takes the same branch as the original
projection loop, even if several columns or optimal labels could work.
This preserves the label, call count and Gram work when installing the
metered loop. -/
namespace Multiflow.DoubleClique.MeasuredProjection

open CapacityRays Island RawPriceProgress RawPriceLoop
open private RawPriceLoop.ask RawPriceLoop.step RawPriceLoop.Outcome RawPriceLoop.Outcome.done
  RawPriceLoop.Outcome.add RawPriceLoop.run from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
open private RawStepWork.round RawStepWork.Round RawStepWork.Round.action RawStepWork.Action
  RawStepWork.Action.done RawStepWork.Action.add RawStepWork.run from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
variable {n m : ℕ} {G : Network n m} {H : ℕ}

abbrev forget (f : RawStepWork.MeteredOracle G H) : Oracle G H := fun b legal => (f b legal).1

private theorem ask_eq (f : Oracle G H) (b : Fin G.nE → ℕ) (h : ∀ e, b e ≤ limit G.nE H) :
    RawPriceLoop.ask f b h = f b h := by
  have transport (v : Fin G.nE → ℕ) (eq : v = b) (h' : ∀ e, v e ≤ limit G.nE H) :
      (eq ▸ f v h' : Reply G b H) = f b h := by subst v; rfl
  exact transport _ _ _

private theorem oracle_label (f : RawStepWork.MeteredOracle G H) {b d : Fin G.nE → ℕ}
    (eq : b = d) (hb : ∀ e, b e ≤ limit G.nE H) (hd : ∀ e, d e ≤ limit G.nE H) :
    (f b hb).1.label = (f d hd).1.label := by cases eq; rfl

private theorem oracle_data (f : RawStepWork.MeteredOracle G H) {b d : Fin G.nE → ℕ}
    (eq : b = d) (hb : ∀ e, b e ≤ limit G.nE H) (hd : ∀ e, d e ≤ limit G.nE H) :
    (f b hb).1.den = (f d hd).1.den ∧ (f b hb).1.paths = (f d hd).1.paths := by cases eq; exact ⟨rfl,rfl⟩

private def actionKey {c : Fin G.nE → ℕ} {rs : List (Ray G)} :
    RawStepWork.Action c rs → Pinned G ⊕ Ray G
  | .done g _ _ => .inl g
  | .add r _ _ => .inr r

private def stepKey {c : Fin G.nE → ℕ} {rs : List (Ray G)} :
    RawPriceLoop.Outcome c rs → Pinned G ⊕ Ray G
  | .done g _ => .inl g
  | .add r _ _ => .inr r

private theorem round_key (c : Fin G.nE → ℕ) (rs : List (Ray G)) (keep : Kept c rs)
    (len : rs.length ≤ G.nE) (dir : Direction G c rs) (f : RawStepWork.MeteredOracle G H) :
    actionKey (RawStepWork.Round.action (RawStepWork.round c H rs keep len dir f)) =
    stepKey (RawPriceLoop.step c H rs keep len dir (forget f)) := by
  cases dir with
  | zero old same eqn =>
    have e : (fun i : Fin G.nE => (RawStepWork.stationary rs).1[i]) = aggregate rs :=
      funext (RawStepWork.stationary_spec rs).1
    simp only [RawStepWork.round, RawPriceLoop.step, ask_eq, actionKey, stepKey, forget]
    exact congrArg Sum.inl (oracle_label f e _ _)
  | move old same u a pos eqn orth unit norm =>
    have e : (fun i : Fin G.nE => (RawStepWork.moving old u H).1[i]) = fun i => (query old u H i).1 :=
      funext (RawStepWork.moving_spec old u H).1
    simp only [RawStepWork.round, RawPriceLoop.step, ask_eq, forget]
    split <;> rename_i fa <;> split <;> rename_i fb
    all_goals try contradiction
    all_goals rw [(RawStepWork.choose_spec ..).1] at fa
    all_goals simp only [ask_eq,forget] at fb
    all_goals
      have legal (i) : (query old u H i).1 ≤ limit G.nE H := by
        have cap : old.length ≤ G.nE := by simpa [←same] using len
        have bound := (query_spec c old u H a pos eqn unit i).2.1
        have mul := Nat.mul_le_mul_left (penalty G.nE H) (Nat.mul_le_mul_left 2 cap)
        unfold limit
        omega
      rw [(oracle_data f e _ legal).1, (oracle_data f e _ legal).2, e] at fa
      first | contradiction | cases Option.some.inj (fa.symm.trans fb); rfl

private theorem run_eq (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H)
    (fuel : ℕ) (rs : List (Ray G)) (keep : Kept c rs)
    (len : rs.length+fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs) + fuel) :
    let r := RawStepWork.run c H f fuel rs keep len budget
    (r.label,r.calls,r.projectionOps) =
      RawPriceLoop.run c H (RawPriceProjection.directionWithWork c) (forget f) fuel rs keep len budget := by
  induction fuel generalizing rs with
  | zero =>
    let dir := (RawPriceProjection.directionWithWork c rs).1
    have same := round_key c rs keep (by omega) dir f
    dsimp only
    rw [RawStepWork.run, RawPriceLoop.run]
    dsimp only
    split <;> rename_i ha <;> split <;> rename_i hb
    all_goals try contradiction
    all_goals rw [ha,hb] at same
    all_goals simp [actionKey,stepKey] at same
    all_goals simp_all
  | succ fuel ih =>
    let dir := (RawPriceProjection.directionWithWork c rs).1
    have same := round_key c rs keep (by omega) dir f
    dsimp only
    rw [RawStepWork.run, RawPriceLoop.run]
    dsimp only
    split <;> rename_i ha <;> split <;> rename_i hb
    all_goals rw [ha,hb] at same
    all_goals simp [actionKey,stepKey] at same
    all_goals subst_vars
    all_goals try rfl
    all_goals
      rw [← ih]
      simp [Nat.add_comm]

/-- Metering a complete rank path preserves the exact label as well as the
number of queries and the Gram arithmetic exposed by the pricing interface. -/
theorem solve_eq (c : Fin G.nE → ℕ) (f : RawStepWork.MeteredOracle G H) :
    let r := RawStepWork.solve c H f
    (r.label, r.calls, r.projectionOps) = RawPriceProjection.solveMeasured c H (forget f) :=
  run_eq ..

end Multiflow.DoubleClique.MeasuredProjection
