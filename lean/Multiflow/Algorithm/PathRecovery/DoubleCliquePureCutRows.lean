import Multiflow.Existence.InternalEdges.DoubleCliqueComponentActive

/-! Tight pinned rows at a pure midpoint, using the signs on the two
physical sleeve copies. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset

/-- A pure bank attaches both colors to their nonowner. Increasing the
red share decreases the blue share by the same amount. Its single
difference row therefore kills both separate directional balances. -/
theorem pure_raw_zero {E : Type*} [Fintype E] (B : Bank E)
    (kind : B.kind = .difference) (opposite : ∀ e, B.incident e = true → B.redPlus e = !B.bluePlus e)
    (z : E → ℝ) (hz : homogeneous B z) : dot (raw B true) z = 0 ∧ dot (raw B false) z = 0 := by
  have opp (e : E) : raw B false e = -raw B true e := by
    cases h : B.incident e with
    | false => simp [raw,h]
    | true => cases b : B.bluePlus e <;> simp [raw,h,opposite e h,b,sign]
  have neg : dot (raw B false) z = -dot (raw B true) z := by
    simp only [dot,opp,neg_mul,sum_neg_distrib]
  have eq : dot (raw B true) z = dot (raw B false) z := by simpa [homogeneous,kind,balanced] using hz
  constructor <;> linarith

variable {H : Network 2 2}

theorem pure_balance_at_target (J : LocalIsland H) (C : Fin H.nE → ℝ) (S : Stock H)
    (nn : ∀ v ∈ S, 0 ≤ v.2) (cap : ∀ e, load S e ≤ C e)
    (target : value S = J.constantRow (.midpoint 0 0) C) :
    dominance (fun i => J.rootMass C (.inl i)) 0 = dominance (fun j => J.rootMass C (.inr j)) 0 := by
  let x := fun i => J.rootMass C (.inl i)
  let y := fun j => J.rootMass C (.inr j)
  have feasible (s : Site 2 2) : cost x y (.midpoint 0 0) ≤ cost x y s := by
    obtain ⟨f,rows⟩ := J.constant_row_realized s
    have h := realWeakDuality _ (pinned_admissible f.val f.property) S nn C cap
    rw [target,rows] at h
    exact (J.doubled_row_eq_cost C (.midpoint 0 0)) ▸ (J.doubled_row_eq_cost C s) ▸
      mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have eq := ((pure_constant_feasible x y).mp feasible).1
  change dominance x 0 = dominance y 0
  simp only [dominance,Fin.sum_univ_two]
  linarith

/-- Strict slack forces every tight pinned test to be constant on the
ordinary core. If its two measured dominance derivatives vanish, every
such test has the same derivative as the midpoint target. -/
theorem pure_active_direction (J : LocalIsland H) (C D : Fin H.nE → ℝ) (S : Stock H)
    (nn : ∀ v ∈ S, 0 ≤ v.2) (cap : ∀ e, load S e ≤ C e)
    (slack : ∀ e, J.stub e = none → (H.edge e).1 ≠ (H.edge e).2 → load S e < C e)
    (red : dominance (fun i => J.rootMass D (.inl i)) 0 = 0)
    (blue : dominance (fun j => J.rootMass D (.inr j)) 0 = 0)
    (f : Pinned H) (tight : value S = ∑ e, lengthOf (G := H) f.val e * C e) :
    (∑ e, lengthOf (G := H) f.val e * D e) = J.constantRow (.midpoint 0 0) D := by
  let x := fun i => J.rootMass D (.inl i)
  let y := fun j => J.rootMass D (.inr j)
  change dominance x 0 = 0 at red
  change dominance y 0 = 0 at blue
  simp only [dominance,Fin.sum_univ_two] at red blue
  have eq := pure_direction_of_balance x y (by linarith) (by linarith) (f.val J.base)
  have costs (s : Site 2 2) : cost x y s = 2 * J.constantRow s D := (J.doubled_row_eq_cost D s).symm
  rw [costs,costs] at eq
  rw [(J.active_eq_constant C S nn cap slack f tight).2 D]
  linarith

end Multiflow.DoubleClique.Island.SignedRows
