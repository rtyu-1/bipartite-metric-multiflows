import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerTraffic

/-! The exterior deficit is evaluated on one stock, independently of a
choice of center label. At equality the stock saturates every positively
priced exterior edge of the minimizing witness. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm Finset
noncomputable section
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

def SingleArm.deficit (S : SingleArm D s) (F : Stock B.G) (U : Row n m) : ℝ :=
  2*(value F - ∑ e ∈ univ \ D.armSet,
    lengthOf (minimizingPin D (S.profileOf U)).val e * load F e)

/-- The deficit is at least the negative normalized exterior price.
Equality means every exterior edge with positive price is saturated. -/
theorem SingleArm.deficit_bound (S : SingleArm D s) (F : Stock B.G) (U : Row n m)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) :
    -(S.price U : ℝ) ≤ S.deficit F U ∧
    (S.deficit F U = -(S.price U : ℝ) ↔
      ∀ e, e ∉ D.armSet → load F e < B.c e →
        lengthOf (minimizingPin D (S.profileOf U)).val e = 0) := by
  classical
  let f := minimizingPin D (S.profileOf U)
  let l := lengthOf f.val
  let A : Finset (Fin B.G.nE) := univ \ D.armSet
  have nonneg (e) : 0 ≤ l e := (pinned_admissible f.val f.property).1 e
  have le (e) : l e * load F e ≤ l e * B.c e :=
    mul_le_mul_of_nonneg_left (valid.2 e) (nonneg e)
  have total := sum_le_sum (s:=A) (fun e _ => le e)
  have price := S.cast_price U
  change (S.price U : ℝ) = 2*(∑ e ∈ A, l e * B.c e) - 2*terminalCeiling B.G B.c at price
  rw [← (ceiling_iff_saturated valid).mpr sat] at price
  unfold deficit
  change _ ≤ 2*(value F - ∑ e ∈ A, l e * load F e) ∧
    (2*(value F - ∑ e ∈ A, l e * load F e) = _ ↔ _)
  refine ⟨by linarith only [price,total],?_⟩
  constructor
  · intro h e off slack
    have eq : (∑ j ∈ A, l j * load F j) = ∑ j ∈ A, l j * B.c j := by linarith only [price,h]
    have one := ((sum_eq_sum_iff_of_le (s:=A) (fun j _ => le j)).mp eq) e (by simp [A,off])
    exact (mul_eq_zero.mp (show l e * ((B.c e : ℝ)-load F e) = 0 by linarith only [one])).resolve_right
      (sub_ne_zero.mpr (ne_of_gt slack))
  · intro flat
    have eq : (∑ j ∈ A, l j * load F j) = ∑ j ∈ A, l j * B.c j := by
      apply sum_congr rfl
      intro j mem
      rcases (valid.2 j).lt_or_eq with slack|full
      · have z : l j=0 := flat j (mem_sdiff.mp mem).2 slack
        simp [z]
      · rw [full]
    linarith only [price,eq]

end
end Karzanov.DoubleClique.Island.ExteriorPrice
