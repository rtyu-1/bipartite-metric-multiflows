import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerSupport
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerBounds

/-! Lift the finite two-half corner certificate across all changes of
root names and both orientations of the complete bipartite metric. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open CornerCheck SingleArm
variable {n m a b : ℕ}

private theorem mapped_step (e : LabelMap n m a b) (lo : Triple n m → ℤ) (hi : Triple a b → ℤ)
    (h : ∀ U, hi (e.triple U) = lo U) (R U : Triple n m) :
    cornerStep hi (e.triple R) (e.triple U) = cornerStep lo R U := by
  simp only [cornerStep,e.triple_meet,e.triple_join,e.triple_injective.eq_iff,h]
  simp only [LabelMap.triple,e.mid]

theorem mapped_bound (e : LabelMap n m a b) (s c : Terminal n m) (k : ℕ) (U : Triple n m) :
    cornerBound (e.term s) (e.term c) k (e.triple U) = cornerBound s c k U := by
  induction k generalizing U with
  | zero => exact e.strongLow_eq s U
  | succ k ih =>
    have hs : (natural (e.term s),natural (e.term c),natural (e.term c)) =
        e.triple (natural s,natural c,natural c) := by simp [LabelMap.triple,e.root]
    have hc : (natural (e.term c),natural (e.term s),natural (e.term c)) =
        e.triple (natural c,natural s,natural c) := by simp [LabelMap.triple,e.root]
    simp only [cornerBound,ih,hs,hc,mapped_step e _ _ ih]

theorem mapped_corner_check (e : LabelMap n m a b) (s c : Terminal n m) (U : Triple n m) :
    TwoCornerCheck (e.term s) (e.term c) (e.triple U) ↔ TwoCornerCheck s c U := by
  unfold TwoCornerCheck
  rw [mapped_bound]
  simp only [e.root,LabelMap.triple,e.distance]

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
