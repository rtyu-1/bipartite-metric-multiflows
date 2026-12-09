import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorCenterElimination

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
open private star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem far_label {b : Terminal n m} {x : Site n m} (cross : dist s b=1)
    (far : 6 ≤ siteDist x (natural s) + siteDist x (natural b)) :
    (∃ c, x=natural c ∧ dist s c=2) ∨ (siteDist x (natural s)=2 ∧ siteDist x (natural b)=4) ∨
      (midIndicator x=1 ∧ siteDist x (natural s)=3 ∧ siteDist x (natural b)=3) := by
  have imp {k} (i j : Fin k) : (if i=j then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases b <;> first
    | (solve | simp [dist,imp] at cross)
    | (cases x with
      | center => simp [natural,siteDist] at far
      | left a =>
        first
        | (left; refine ⟨.inl a,rfl,?_⟩; simp [dist]; intro e; subst a; simp [natural,siteDist,leftPrice] at far)
        | (right; left; simp [natural,siteDist,leftPrice] at far ⊢; split at far <;> simp_all)
      | right a =>
        first
        | (left; refine ⟨.inr a,rfl,?_⟩; simp [dist]; intro e; subst a; simp [natural,siteDist,rightPrice] at far)
        | (right; left; simp [natural,siteDist,rightPrice] at far ⊢; split at far <;> simp_all)
      | midpoint a b =>
        right; right
        simp [natural,siteDist,leftPrice,rightPrice,midIndicator] at far ⊢
        split_ifs at * <;> simp_all)

/-- Two forms survive at price minus four. In both forms the selected label
is an opposite terminal. The common other label is either a different
same-color terminal or a midpoint incident with neither selected root. -/
theorem SingleArm.minus_four_survivors (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3)
    (h : S.price (W i) = -4) :
    ∃ b : Terminal n m, dist s b=1 ∧ W i i=natural b ∧ W i (i+1)=W i (i+2) ∧
      ((∃ c, W i (i+1)=natural c ∧ dist s c=2) ∨
        (midIndicator (W i (i+1))=1 ∧ siteDist (W i (i+1)) (natural s)=3 ∧ siteDist (W i (i+1)) (natural b)=3)) := by
  obtain ⟨b,cross,own⟩ := S.minus_four_opposite dual law T i h
  obtain ⟨tied,_,far⟩ := S.minus_four_shape dual law T i h
  rw [own] at far
  refine ⟨b,cross,own,tied,?_⟩
  rcases far_label cross far with named|⟨arm,four⟩|mid
  · exact Or.inl named
  · have stop := S.four_lower dual (W i) (W i (i+1)) i (own ▸ four)
    have bill := star_cyclic s (W i) i (W i (i+1))
    rw [own,← tied,(siteDist_eq_zero _ _).mpr rfl,arm,four] at bill
    rw [bill,h] at stop
    norm_num at stop
  · exact Or.inr mid

end Multiflow.DoubleClique.Island.ExteriorPrice
