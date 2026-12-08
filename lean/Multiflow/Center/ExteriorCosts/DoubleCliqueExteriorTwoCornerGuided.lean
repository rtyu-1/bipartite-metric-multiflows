import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerBounds

/-! A fixed uncrossing schedule for two equal same-side nominations.
Only the two selected chords and the star centered at the first label are
needed for its starting bound. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SitePrice SingleArm
variable {n m : ℕ}

private def kernelLow (s : Terminal n m) (U : Triple n m) : ℤ :=
  max (test s U U.1) (max (strengthen (fee₀ s U)) (strengthen (fee₁ s U)))

private theorem kernelLow_le (s : Terminal n m) (U : Triple n m) : kernelLow s U ≤ strongLow s U := by
  unfold kernelLow strongLow low
  omega

private def mixedStep (M J : Triple n m → ℤ) (R U : Triple n m) : ℤ :=
  let V := pair join U R
  let w := 2 * (M (pair meet U R) + 1)
  let v := if U = V then w else (w + J V + 1) / 2
  roundUp ((midIndicator U.1 : ℤ) + midIndicator U.2.1 + midIndicator U.2.2) v

private theorem mixedStep_le {M J B : Triple n m → ℤ} (ml : ∀ x, M x ≤ B x) (jl : ∀ x, J x ≤ B x)
    (R U : Triple n m) : mixedStep M J R U ≤ cornerStep B R U := by
  have a := ml (pair meet U R)
  have b := jl (pair join U R)
  unfold mixedStep cornerStep roundUp
  dsimp only
  split_ifs <;> omega

private def stageOne (s c : Terminal n m) : Triple n m → ℤ :=
  mixedStep (kernelLow s) (kernelLow s) (natural s,natural c,natural c)
private def stageTwo (s c : Terminal n m) : Triple n m → ℤ :=
  mixedStep (stageOne s c) (kernelLow s) (natural c,natural s,natural c)
private def stageThree (s c : Terminal n m) : Triple n m → ℤ :=
  mixedStep (stageTwo s c) (stageTwo s c) (natural s,natural c,natural c)

private theorem stageOne_le (s c : Terminal n m) (U : Triple n m) : stageOne s c U ≤ cornerBound s c 1 U :=
  (mixedStep_le (kernelLow_le s) (kernelLow_le s) _ U).trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem stageTwo_le (s c : Terminal n m) (U : Triple n m) : stageTwo s c U ≤ cornerBound s c 2 U := by
  have left := stageOne_le s c
  have right (V : Triple n m) : kernelLow s V ≤ cornerBound s c 1 V := (kernelLow_le s V).trans (le_max_left _ _)
  exact (mixedStep_le left right _ U).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem stageThree_le (s c : Terminal n m) (U : Triple n m) : stageThree s c U ≤ cornerBound s c 3 U :=
  (mixedStep_le (stageTwo_le s c) (stageTwo_le s c) _ U).trans ((le_max_left _ _).trans (le_max_right _ _))

private def covers (s : Terminal n m) (U : Triple n m) (v : ℤ) : Prop :=
  0 ≤ 2*v + (siteDist (natural s) U.1 : ℤ) + (siteDist (natural s) U.2.1 : ℤ)

private instance (s : Terminal n m) (U : Triple n m) (v : ℤ) : Decidable (covers s U v) :=
  inferInstanceAs (Decidable (0 ≤ _))

/-- Test the cheaper certificates first. The third certificate uses the
second on both the meet and reverse join of the first barrier. -/
def guidedCheck (s c : Terminal n m) (U : Triple n m) : Prop :=
  covers s U (stageOne s c U) ∨ covers s U (stageTwo s c U) ∨ covers s U (stageThree s c U)

instance (s c : Terminal n m) (U : Triple n m) : Decidable (guidedCheck s c U) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem guided_ok_le (s c : Terminal n m) (U : Triple n m) (h : guidedCheck s c U) : TwoCornerCheck s c U := by
  have ab : cornerBound s c 1 U ≤ cornerBound s c 2 U := le_max_left _ _
  have bc : cornerBound s c 2 U ≤ cornerBound s c 3 U := le_max_left _ _
  have a := stageOne_le s c U
  have b := stageTwo_le s c U
  have c' := stageThree_le s c U
  rcases h with h|h|h <;> unfold covers at h <;> unfold TwoCornerCheck <;> omega

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
