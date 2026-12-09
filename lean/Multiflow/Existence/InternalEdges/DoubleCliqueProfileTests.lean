import Multiflow.Existence.InternalEdges.DoubleCliqueLocalTests
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRank

/-! One finite test system for simultaneous real path feasibility on
different island networks, with just the live sleeve coordinates. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

structure TestNetwork (E : Type*) [Fintype E] where
  p : ℕ
  q : ℕ
  graph : Network p q
  base : Fin graph.nE → ℝ
  slope : Fin graph.nE → E → ℝ
  target : ℝ
  targetSlope : E → ℝ
  nonnegative : ∀ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
    ∀ e, 0 ≤ affineAmount (base e) (slope e) x

namespace TestNetwork

variable (N : TestNetwork E)

def routes (x : E → ℝ) := Reaches N.graph
  (fun e => affineAmount (N.base e) (N.slope e) x) (affineAmount N.target N.targetSlope x)

abbrev Tests (N : I → TestNetwork E) := (E × Bool) ⊕ (Σ i : I, Pinned (N i).graph)

noncomputable def rows (N : I → TestNetwork E) : Matrix (Tests N) E ℝ
  | .inl (e,b), j => if j = e then (if b then 1 else -1) else 0
  | .inr ⟨i,f⟩, j => shareRows (N i).graph (N i).slope (N i).targetSlope f j

noncomputable def rhs (N : I → TestNetwork E) : Tests N → ℝ
  | .inl (_,b) => if b then 0 else -1
  | .inr ⟨i,f⟩ => shareRhs (N i).graph (N i).base (N i).target f

private theorem box_value (N : I → TestNetwork E) (x : E → ℝ) (e : E) (b : Bool) :
    (rows N).mulVec x (.inl (e,b)) = if b then x e else -x e := by
  change (∑ j, (if j = e then (if b then (1 : ℝ) else -1) else 0) * x j) = _
  cases b <;> simp [ite_mul]

/-- Includes the two box rows for each live physical share. Hence an
unconstrained coordinate cannot be hidden in the uniqueness argument. -/
theorem exact (N : I → TestNetwork E) (dual : ∀ i, PinnedDuality (N i).graph) (x : E → ℝ) :
    (∀ t, rhs N t ≤ (rows N).mulVec x t) ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ i, (N i).routes x) := by
  have test (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (i : I) :=
    reaches_iff_shareRows (dual i) (N i).base (N i).slope (N i).target
      (N i).targetSlope x ((N i).nonnegative x box)
  constructor
  · intro h
    have box (e : E) : 0 ≤ x e ∧ x e ≤ 1 := by
      have lo := h (.inl (e,true))
      have hi := h (.inl (e,false))
      simp [rhs,box_value] at lo hi
      exact ⟨lo,hi⟩
    exact ⟨box,fun i => (test box i).mpr (fun f => h (.inr ⟨i,f⟩))⟩
  · rintro ⟨box,feas⟩ (⟨e,b⟩ | ⟨i,f⟩)
    · cases b <;> simp [rhs,box_value,(box e).1,(box e).2]
    · exact (test box i).mp (feas i) f

/-- A half-share box row is always slack. Thus only genuine pinned price
rows on a local graph have to be checked for the rank argument. -/
theorem active (N : I → TestNetwork E) (z : E → ℝ)
    (localRows : ∀ i f, shareRhs (N i).graph (N i).base (N i).target f =
      (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec (fun _ => 1/2) f →
      (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec z f = 0) :
    ∀ t, rhs N t = (rows N).mulVec (fun _ => 1/2) t → (rows N).mulVec z t = 0 := by
  rintro (⟨e,b⟩ | ⟨i,f⟩) h
  · cases b <;> norm_num [rhs,box_value] at h
  · exact localRows i f h

end TestNetwork

end Multiflow.DoubleClique.Island.SignedRows
