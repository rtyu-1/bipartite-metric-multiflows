import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReduction
import Multiflow.Optimization.Pricing.DoubleCliqueResidualQuerySize

/-! Size of the concrete padded child, including its zero-capacity edges.
Every physical edge contributes two incidences, even when it is a loop. -/
namespace Multiflow.DoubleClique.BoundedReduction

open FourValent
open private handshaking from Multiflow.Optimization.Pricing.DoubleCliqueResidualQuerySize

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ) (euler : InnerEuler G c)

/-- A maximum weighted degree D makes the total number of switch crossings
linear in D times the total number of unit copies. Padding reserves two edge
identifiers for every switch vertex. -/
theorem child_size_of_ordinary_degree (D : ℕ) (bound : ∀ v, (∀ t, v ≠ G.terminal t) → degree G c v ≤ D) :
    (child c euler).nV + (child c euler).nE ≤ 3 * G.nV + (10*D + 8) * ∑ e, c e := by
  let U := unitGraph c
  let S := switchGraph c euler
  let d := fun o : Ord U => degree U (fun _ => 1) o.val
  let W := ∑ e, c e
  have mass : (∑ o, d o) ≤ 2*W := by
    have split := Fintype.sum_subtype_add_sum_subtype (fun v => ordinary U v = true)
      (degree U (fun _ => 1))
    have total := handshaking (G := U) (fun _ => 1)
    have copies : U.nE = W := UnitCopyRead.edge_count G c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at total
    calc
      (∑ o, d o) ≤ ∑ v, degree U (fun _ => 1) v := by
        rw [← split]
        exact Nat.le_add_right _ _
      _ = 2*W := total.trans (congrArg (2 * ·) copies)
  have squares : (∑ o, d o * d o) ≤ D * (2*W) := by
    calc
      _ ≤ ∑ o, D * d o := Finset.sum_le_sum fun o _ => Nat.mul_le_mul_right _ (by
        change degree (UnitCopyRead.graph G c) (fun _ => 1) o.val ≤ D
        rw [UnitCopyRead.degree_eq]
        exact bound _ (of_decide_eq_true o.property))
      _ = D * ∑ o, d o := Finset.mul_sum .. |>.symm
      _ ≤ _ := Nat.mul_le_mul_left _ mass
  have halves : (∑ o, d o / 2) ≤ W := by
    have h : 2 * (∑ o, d o / 2) ≤ ∑ o, d o := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun o _ => by omega
    omega
  have vertices : S.nV = G.nV + (∑ o, d o * d o) + ∑ o, d o := by
    simpa [S, switchGraph, U, d, Nat.mul_add, Finset.sum_add_distrib, Nat.add_assoc] using
      switch_vertex_count U (UnitCopyRead.innerEuler G c euler)
  have edges : S.nE = W + ((∑ o, d o * d o) + ∑ o, d o * d o) + ∑ o, d o / 2 := by
    simpa [S, switchGraph, U, d, W, UnitCopyRead.edge_count, Finset.sum_add_distrib,
      Nat.add_assoc] using switch_edge_count U (UnitCopyRead.innerEuler G c euler)
  have padding : (child c euler).nV + (child c euler).nE = S.nV + (S.nE + S.nV * 2) := by
    simp [child, Pad.graph, Pad.Edge, S]
  change _ ≤ 3 * G.nV + (10*D + 8) * W
  rw [padding,vertices,edges]
  nlinarith

theorem child_size_of_degree (D : ℕ) (bound : ∀ v, degree G c v ≤ D) :
    (child c euler).nV + (child c euler).nE ≤ 3 * G.nV + (10*D + 8) * ∑ e, c e :=
  child_size_of_ordinary_degree c euler D (fun v _ => bound v)

/-- A bound in the total capacity alone, without a maximum-degree assumption. -/
theorem child_size :
    (child c euler).nV + (child c euler).nE ≤
      3*G.nV + 20*(∑ e, c e)^2 + 8*(∑ e, c e) := by
  have total := handshaking (G := G) c
  have bound (v : Fin G.nV) : degree G c v ≤ 2 * ∑ e, c e := by
    rw [← total]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (degree G c i)) (Finset.mem_univ v)
  apply (child_size_of_degree c euler _ bound).trans_eq
  ring

/-- Under the two input bounds of BoundedSolver the actual child has
O(V + M³) vertex and edge identifiers, where M is the original edge count. -/
theorem bounded_child_size (small : ∀ e, c e ≤ G.nE + 1)
    (localBound : ∀ v, degree G c v ≤ 4*G.nE) :
    (child c euler).nV + (child c euler).nE ≤
      3*G.nV + (40*G.nE + 8) * (G.nE * (G.nE + 1)) := by
  have capSum : (∑ e, c e) ≤ G.nE * (G.nE + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun e _ => small e))
  have h := child_size_of_degree c euler _ localBound
  have bound := Nat.mul_le_mul_left (40*G.nE + 8) capSum
  rw [← Nat.mul_assoc 10 4 G.nE] at h
  exact h.trans (Nat.add_le_add_left bound _)

end Multiflow.DoubleClique.BoundedReduction
