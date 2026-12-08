import Multiflow.Existence.InternalEdges.DoubleCliqueCutTests
import Multiflow.Center.TerminalArms.DoubleCliqueActiveBalances

/-! Tight rows of the finite simultaneous profile tests are exactly
physical price equalities. At a neutral island only one owner per color
has to be retained. -/
namespace Multiflow.DoubleClique.Island.SignedRows.TestNetwork

open Finset
variable {E : Type*} [Fintype E] (N : TestNetwork E)

noncomputable def capacity (x : E → ℝ) (d : Fin N.graph.nE) :=
  affineAmount (N.base d) (N.slope d) x
noncomputable def change (z : E → ℝ) (d : Fin N.graph.nE) := ∑ j, N.slope d j * z j

private theorem exchange (p : Fin N.graph.nE → ℝ) (x : E → ℝ) :
    (∑ d, p d * N.change x d) = ∑ j, (∑ d, p d * N.slope d j) * x j := by
  simp only [change,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem derivative (z : E → ℝ) (f : Pinned N.graph) :
    (shareRows N.graph N.slope N.targetSlope).mulVec z f =
      (∑ d, lengthOf (G := N.graph) f.val d * N.change z d) - ∑ j, N.targetSlope j * z j := by
  unfold Matrix.mulVec dotProduct shareRows
  simp only [sub_mul,sum_sub_distrib,N.exchange]

theorem tight_price (x : E → ℝ) (f : Pinned N.graph) :
    shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec x f ↔
      affineAmount N.target N.targetSlope x = ∑ d, lengthOf (G := N.graph) f.val d * N.capacity x d := by
  rw [derivative]
  change _ - _ = _ - _ ↔ _ = ∑ d, _ * (N.base d + N.change x d)
  simp only [shareRhs,affineAmount,mul_add,sum_add_distrib]
  constructor <;> intro h <;> linarith

theorem neutral_active (J : LocalIsland N.graph) (S : Stock N.graph)
    (x : E → ℝ) (nn : ∀ a ∈ S, 0 ≤ a.2) (cap : ∀ e, load S e ≤ N.capacity x e)
    (positive : ∀ e t, J.stub e = some t → 0 < N.capacity x e)
    (slack : ∀ e, J.stub e = none → (N.graph.edge e).1 ≠ (N.graph.edge e).2 →
      load S e < N.capacity x e)
    (optimal : value S = J.constantRow .center (N.capacity x))
    (target : affineAmount N.target N.targetSlope x = value S)
    (slope : ∀ z, J.constantRow .center (N.change z) = ∑ j, N.targetSlope j * z j) :
    ∃ A : Finset (Fin N.p), ∃ B : Finset (Fin N.q), A.card ≤ 1 ∧ B.card ≤ 1 ∧
      (∀ a ∈ A, dominance (fun i => J.rootMass (N.capacity x) (.inl i)) a = 0) ∧
      (∀ b ∈ B, dominance (fun i => J.rootMass (N.capacity x) (.inr i)) b = 0) ∧
      ∀ z, (∀ a ∈ A, dominance (fun i => J.rootMass (N.change z) (.inl i)) a = 0) →
        (∀ b ∈ B, dominance (fun i => J.rootMass (N.change z) (.inr i)) b = 0) →
        ∀ f, shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec x f →
          (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0 := by
  obtain ⟨A,B,ha,hb,ra,rb,rows⟩ :=
    J.neutral_active_physical (N.capacity x) S nn cap positive slack optimal
  refine ⟨A,B,ha,hb,ra,rb,fun z za zb f hf => ?_⟩
  have hp := target.symm.trans ((N.tight_price x f).mp hf)
  rw [N.derivative, rows (N.change z) za zb f hp, slope, sub_self]

end Multiflow.DoubleClique.Island.SignedRows.TestNetwork
