import Multiflow.Existence.InternalEdges.DoubleCliqueComponentRows
import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralCutRows

/-! Actual local pinned rows for a center target in the priced branch. -/
namespace Multiflow.DoubleClique.Island.LayoutTest

open Finset CutParity SignedRows
variable {n m : ℕ} {B : LayoutCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : LayoutTest B U fallback)

theorem base_capacity :
    T.network.capacity (fun _ => 1/2) = fun j =>
      (localCap B.G B.c (zeroComponent B.G B.c T.base) T.label j : ℝ) := by
  classical
  let P (e : Fin B.G.nE) := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  have h : extendShare (selectEdge P) (fun _ => (1/2 : ℝ)) = (fun _ => 1/2) := by
    funext e
    cases he : selectEdge P e <;> simp [extendShare,he]
  funext j
  exact (pull_amount (selectEdge P) _ _ _).trans (by
    rw [h]
    apply shareCap_half)

theorem target_value (x : Sleeve B.toUnitCore → ℝ) :
    affineAmount T.network.target T.network.targetSlope x =
      (zeroComponentIsland B.G B.c T.base T.ordinary T.label).constantRow T.site (T.network.capacity x) := by
  symm
  apply price_affine

theorem target_change (z : Sleeve B.toUnitCore → ℝ) :
    (zeroComponentIsland B.G B.c T.base T.ordinary T.label).constantRow T.site (T.network.change z) =
      ∑ j, T.network.targetSlope j * z j := by
  unfold LocalIsland.constantRow TestNetwork.change
  simp only [mul_sum,sum_mul,mul_assoc,LayoutTest.network,cutTest,LocalIsland.constantRow]
  rw [sum_comm]

theorem positive_stub (e) (t) (h : (zeroComponentIsland B.G B.c T.base T.ordinary T.label).stub e = some t) :
    0 < T.network.capacity (fun _ => 1/2) e := by
  rw [T.base_capacity]
  let V := zeroComponent B.G B.c T.base
  obtain ⟨⟨d,b⟩,rfl⟩ := (copyNumber B.G).surjective e
  change physicalStub B.G V T.label _ = some t at h
  change 0 < (localCap B.G B.c V T.label _ : ℝ)
  by_cases p : (B.G.edge d).1 ∈ V <;> by_cases q : (B.G.edge d).2 ∈ V <;>
    simp [physicalStub,localCap,p,q,B.one] at h ⊢

/-- In the measured network all active price tests follow from at most
one tight root equation of each color. No optimum, internal slack, or
root positivity is required from the caller. -/
theorem measured_active (hs : T.site = .center) :
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let N := T.network
    let C := N.capacity (fun _ => 1/2)
    ∃ A : Finset (Fin T.p), ∃ D : Finset (Fin T.q), A.card ≤ 1 ∧ D.card ≤ 1 ∧
      (∀ a ∈ A, dominance (fun i => J.rootMass C (.inl i)) a = 0) ∧
      (∀ b ∈ D, dominance (fun i => J.rootMass C (.inr i)) b = 0) ∧
      ∀ z, (∀ a ∈ A, dominance (fun i => J.rootMass (N.change z) (.inl i)) a = 0) →
        (∀ b ∈ D, dominance (fun i => J.rootMass (N.change z) (.inr i)) b = 0) →
        ∀ f, shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
          (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0 := by
  obtain ⟨S,opt,eq,slack⟩ := T.strictStock
  apply T.network.neutral_active _ S _ opt.1.1 _ T.positive_stub _ _ _ _
  · rw [T.base_capacity]
    exact opt.1.2
  · rw [T.base_capacity]
    exact slack
  · rw [T.base_capacity,← hs]
    exact eq
  · rw [T.target_value,T.base_capacity]
    exact eq.symm
  · intro z
    rw [← hs]
    exact T.target_change z

end Multiflow.DoubleClique.Island.LayoutTest

namespace Multiflow.DoubleClique.Island.ComponentTest

open Finset CutParity SignedRows
variable {n m : ℕ} {B : PricedCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : ComponentTest B U fallback)

theorem base_capacity :
    T.network.capacity (fun _ => 1/2) = fun j =>
      (localCap B.G B.c (zeroComponent B.G B.c T.base) T.label j : ℝ) :=
  T.toLayout.base_capacity

theorem target_value (x : Sleeve B.toUnitCore → ℝ) :
    affineAmount T.network.target T.network.targetSlope x =
      (zeroComponentIsland B.G B.c T.base T.ordinary T.label).constantRow T.site (T.network.capacity x) :=
  T.toLayout.target_value x

theorem target_change (z : Sleeve B.toUnitCore → ℝ) :
    (zeroComponentIsland B.G B.c T.base T.ordinary T.label).constantRow T.site (T.network.change z) =
      ∑ j, T.network.targetSlope j * z j :=
  T.toLayout.target_change z

theorem positive_stub (e) (t) (h : (zeroComponentIsland B.G B.c T.base T.ordinary T.label).stub e = some t) :
    0 < T.network.capacity (fun _ => 1/2) e :=
  T.toLayout.positive_stub e t h

/-- In the measured network all active price tests follow from at most
one tight root equation of each color. No optimum, internal slack, or
root positivity is required from the caller. -/
theorem measured_active (hs : T.site = .center) :
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let N := T.network
    let C := N.capacity (fun _ => 1/2)
    ∃ A : Finset (Fin T.p), ∃ D : Finset (Fin T.q), A.card ≤ 1 ∧ D.card ≤ 1 ∧
      (∀ a ∈ A, dominance (fun i => J.rootMass C (.inl i)) a = 0) ∧
      (∀ b ∈ D, dominance (fun i => J.rootMass C (.inr i)) b = 0) ∧
      ∀ z, (∀ a ∈ A, dominance (fun i => J.rootMass (N.change z) (.inl i)) a = 0) →
        (∀ b ∈ D, dominance (fun i => J.rootMass (N.change z) (.inr i)) b = 0) →
        ∀ f, shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
          (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0 :=
  T.toLayout.measured_active hs

end Multiflow.DoubleClique.Island.ComponentTest
