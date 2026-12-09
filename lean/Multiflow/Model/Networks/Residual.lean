import Multiflow.Model.Networks.ChangeData
import Multiflow.Model.Networks.Model
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! A parity-preserving bounded-data reduction on the original graph. This uses
even integral reservations, so parity follows edge by edge, including loops.
For a feasible stock of length h the residual capacities are at most 2h+1 and
each residual demand at most 2h. Any half-integral residual stock lifts. -/
namespace Multiflow
namespace Residual
variable {G : Instance}

private noncomputable def reserve (w : ℝ) : Nat := 2 * ⌊w / 2⌋₊

private noncomputable def whole (F : RealStock G) : NatStock G :=
  F.map fun e => (e.1, reserve e.2)

private noncomputable def remainder (F : RealStock G) : RealStock G :=
  F.map fun e => (e.1, e.2 - (reserve e.2 : ℝ))

private theorem remainder_bounds {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w - (reserve w : ℝ) ∧ w - (reserve w : ℝ) < 2 := by
  have lo := Nat.floor_le (show 0 ≤ w / 2 by linarith)
  have hi := Nat.lt_floor_add_one (w / 2)
  unfold reserve
  push_cast
  constructor <;> linarith

private theorem sum_bounds (F : RealStock G) (keep : Route G → Bool)
    (hn : ∀ e ∈ F, 0 ≤ e.2) :
    Stock.weightWhere F keep =
        ((Stock.weightWhere (whole F) keep : Nat) : ℝ) + Stock.weightWhere (remainder F) keep ∧
    0 ≤ Stock.weightWhere (remainder F) keep ∧
    Stock.weightWhere (remainder F) keep ≤ 2 * (F.length : ℝ) ∧
    Stock.weightWhere (whole F) keep % 2 = 0 := by
  induction F with
  | nil => simp [whole, remainder, Stock.weightWhere]
  | cons pw rest ih =>
    obtain ⟨p,w⟩ := pw
    have ⟨eqn, pos, bd, even⟩ := ih (fun e he => hn e (List.mem_cons_of_mem _ he))
    have ⟨wlo, whi⟩ := remainder_bounds (w := w) (hn (p,w) (by simp))
    have hr : reserve w % 2 = 0 := by simp [reserve]
    change _ = (((if keep p then reserve w else 0) +
      Stock.weightWhere (whole rest) keep : Nat) : ℝ) + _ ∧ _
    simp only [whole, remainder, List.map_cons, Stock.weightWhere, List.length_cons,
      Nat.cast_add, Nat.cast_one] at *
    by_cases yes : keep p = true <;> simp [yes, Nat.add_mod, hr, even] <;>
      constructor <;> first | linarith | constructor <;> linarith

/-- The half-unit encoding of an integral stock doubles all multiplicities. -/
def doubleWeights (F : NatStock G) : NatStock G := F.map fun e => (e.1, 2 * e.2)

theorem sum_doubleWeights (F : NatStock G) (keep : Route G → Bool) :
    Stock.weightWhere (doubleWeights F) keep = 2 * Stock.weightWhere F keep :=
  Stock.weightWhere_map F id (2 * ·) (by decide) (Nat.mul_add 2) _

/-- Transfer an arbitrary residual solution and restore the saved integral paths. -/
theorem lift {c : Fin G.nE → Nat} {d : Commodity → Nat} (B : NatStock G)
    (q : ∀ k, d k + B.amount k = G.demand k)
    (cap : ∀ e, c e + B.load e ≤ G.capacity e)
    (sol : (G.withData c d).HalfIntegrallyFeasible) : G.HalfIntegrallyFeasible := by
  obtain ⟨T, ht, he⟩ := sol
  let back : NatStock G := T.map fun pw => (pw.1.forgetData, pw.2)
  refine ⟨back ++ doubleWeights B, ?_, ?_⟩
  · intro k
    have hb : back.amount k = T.amount k :=
      Stock.weightWhere_map T Route.forgetData id rfl (fun _ _ => rfl) _
    rw [NatStock.amount_append, hb, ht, show (doubleWeights B).amount k =
      2 * B.amount k from sum_doubleWeights B _]
    change 2 * d k + 2 * B.amount k = _
    have := q k
    omega
  · intro e
    have hb : back.load e = T.load e :=
      Stock.weightWhere_map T Route.forgetData id rfl (fun _ _ => rfl) _
    rw [NatStock.load_append, hb, show (doubleWeights B).load e =
      2 * B.load e from sum_doubleWeights B _]
    have h := he e
    change T.load e ≤ 2 * c e at h
    have := cap e
    omega

/-- Reduce to bounded data on exactly the same edges and vertices, while
preserving real feasibility, joint parity, and half-integral recovery. -/
theorem bounded_residual (G : Instance) (F : RealStock G)
    (hn : ∀ e ∈ F, 0 ≤ e.2) (hq : ∀ k, F.amount k = (G.demand k : ℝ))
    (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ)) :
    ∃ (c : Fin G.nE → Nat) (d : Commodity → Nat),
      (∀ e, c e ≤ 2 * F.length + 1) ∧ (∀ k, d k ≤ 2 * F.length) ∧
      ((G.withData c d).JointEuler ↔ G.JointEuler) ∧
      (G.withData c d).FractionallyFeasible ∧
      ((G.withData c d).HalfIntegrallyFeasible → G.HalfIntegrallyFeasible) := by
  let B := whole F
  let R := remainder F
  let d (k : Commodity) := G.demand k - B.amount k
  let u (e : Fin G.nE) := G.capacity e - B.load e
  let c (e : Fin G.nE) := min (u e) (2 * F.length + u e % 2)
  have q (k : Commodity) := sum_bounds F (fun p => decide (p.commodity = k)) hn
  have a (e : Fin G.nE) := sum_bounds F (fun p => p.uses e) hn
  change ∀ k, F.amount k = (B.amount k : ℝ) + R.amount k ∧
    0 ≤ R.amount k ∧ R.amount k ≤ 2 * (F.length : ℝ) ∧ B.amount k % 2 = 0 at q
  change ∀ e, F.load e = (B.load e : ℝ) + R.load e ∧
    0 ≤ R.load e ∧ R.load e ≤ 2 * (F.length : ℝ) ∧ B.load e % 2 = 0 at a
  have qle k : B.amount k ≤ G.demand k := by
    exact_mod_cast (show (B.amount k : ℝ) ≤ (G.demand k : ℝ) by
      linarith [(q k).1, (q k).2.1, hq k])
  have ale e : B.load e ≤ G.capacity e := by
    exact_mod_cast (show (B.load e : ℝ) ≤ (G.capacity e : ℝ) by
      linarith [(a e).1, (a e).2.1, hc e])
  have rq k : R.amount k = (d k : ℝ) := by
    rw [show (d k : ℝ) = (G.demand k : ℝ) - (B.amount k : ℝ) from Nat.cast_sub (qle k)]
    linarith [(q k).1, hq k]
  have ru e : R.load e ≤ (u e : ℝ) := by
    rw [show (u e : ℝ) = (G.capacity e : ℝ) - (B.load e : ℝ) from Nat.cast_sub (ale e)]
    linarith [(a e).1, hc e]
  refine ⟨c, d, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    dsimp [c]
    omega
  · intro k
    exact_mod_cast (show (d k : ℝ) ≤ 2 * (F.length : ℝ) by rw [← rq]; exact (q k).2.2.1)
  · apply Instance.jointEuler_withData_iff
    · intro e
      have := (a e).2.2.2
      have := ale e
      dsimp [c,u]
      omega
    · intro k
      have := (q k).2.2.2
      have := qle k
      dsimp [d]
      omega
  · let T : RealStock (G.withData c d) := R.map fun pw => (pw.1.withData c d, pw.2)
    refine ⟨T, ?_, ?_, ?_⟩
    · intro pw hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hr
      exact (remainder_bounds (hn orig ho)).1
    · intro k
      exact (Stock.weightWhere_map R (fun p => p.withData c d) id rfl
        (fun _ _ => rfl) (fun p => decide (p.commodity = k))).trans (rq k)
    · intro e
      change T.load e ≤ (min (u e) (2 * F.length + (u e % 2)) : Nat)
      rw [show T.load e = R.load e from Stock.weightWhere_map R (fun p => p.withData c d)
        id rfl (fun _ _ => rfl) (fun p => p.uses e), Nat.cast_min]
      apply le_min (ru e)
      push_cast
      linarith [(a e).2.2.1, show (0:ℝ) ≤ ((u e % 2 : Nat) : ℝ) from Nat.cast_nonneg _]
  · apply lift B
    · intro k
      exact Nat.sub_add_cancel (qle k)
    · intro e
      have := ale e
      dsimp [c, u]
      omega

end Residual
end Multiflow
