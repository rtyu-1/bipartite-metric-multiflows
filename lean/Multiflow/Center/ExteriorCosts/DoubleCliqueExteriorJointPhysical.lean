import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBounds
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorNoFour

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
open private local_slack from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorClosure
open private three_at_two from Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeOwner
open private star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

def entries (i : Fin 3) (U : Row n m) : Triple n m := (U i,U (i+1),U (i+2))

theorem entries_inj (i : Fin 3) : Function.Injective (entries (n:=n) (m:=m) i) := by
  intro U V eq
  have h₀ := congrArg Prod.fst eq
  have h₁ := congrArg (fun X : Triple n m => X.2.1) eq
  have h₂ := congrArg (fun X : Triple n m => X.2.2) eq
  funext j
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂

private theorem owner_iff (s : Terminal n m) (z : Site n m) : owned s z = true ↔ ThreeScan.Own s z := by
  cases z <;> simp [owned,ThreeScan.Own]

private theorem wrong_three (S : SingleArm D s) (law : ThreeOwner B) (U : Row n m) (z : Site n m)
    {a b c : Fin 3} (ba : b≠a) (ca : c≠a)
    (bad : misturn (owned s z) (siteDist z (U a)) (siteDist z (U b)) (siteDist z (U c)) = true) :
    4 ≤ S.price U + (star (fill s U) z : ℤ) := by
  have facts : siteDist z (U a)=3 ∧ (1<siteDist z (U b) ∨ 1<siteDist z (U c) ∨ ¬ ThreeScan.Own s z) := by
    simpa [misturn,Bool.or_eq_true,← owner_iff,or_assoc] using bad
  let P := S.profileOf U
  obtain ⟨k,even⟩ := integral_slack D P z
  change cost D (S.profileOf U) + (star (fill s U) z : ℝ) = 2*(k:ℝ) at even
  rw [← S.cast_price] at even
  have even' : S.price U + (star (fill s U) z : ℤ) = 2*k := by exact_mod_cast even
  have off : z≠.center := by
    rintro rfl
    have three := facts.1
    cases h : U a <;> simp [h,siteDist] at three
  have base := noncentral_lower D P z (Or.inl off)
  change 2 ≤ cost D (S.profileOf U) + (star (fill s U) z : ℝ) at base
  rw [← S.cast_price] at base
  have base' : 2 ≤ S.price U + (star (fill s U) z : ℤ) := by exact_mod_cast base
  have notTwo : S.price U + (star (fill s U) z : ℤ) ≠ 2 := by
    intro two
    obtain ⟨sides,own⟩ := three_at_two S law U z a facts.1 two
    rcases facts.2 with hb|hc|wrong
    · exact (not_lt_of_ge (sides b ba)) hb
    · exact (not_lt_of_ge (sides c ca)) hc
    · exact wrong own
  omega

theorem test_sound (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    (i : Fin 3) (U : Row n m) (z : Site n m) : test s (entries i U) z ≤ S.price U := by
  let a := i
  let b := i+1
  let c := i+2
  let d (j : Fin 3) := siteDist z (U j)
  have ij : a≠b := by fin_cases i <;> decide
  have ik : a≠c := by fin_cases i <;> decide
  have jk : b≠c := by fin_cases i <;> decide
  have area : (star (fill s U) z : ℤ) = ((siteDist z (natural s) + d a + d b + d c : ℕ) : ℤ) := by
    exact_mod_cast star_cyclic s U i z
  change (if d a==4 || d b==4 || d c==4 || misturn (owned s z) (d a) (d b) (d c) ||
      misturn (owned s z) (d b) (d a) (d c) || misturn (owned s z) (d c) (d a) (d b) then (4:ℤ)
    else if central z && central (U a) && central (U b) && central (U c) then 0 else 2) -
      ((siteDist z (natural s) + d a + d b + d c : ℕ) : ℤ) ≤ S.price U
  rw [← area]
  apply sub_le_iff_le_add.mpr
  split
  next bad =>
    simp only [Bool.or_eq_true,beq_iff_eq] at bad
    rcases bad with ((((ha|hb)|hc)|ha)|hb)|hc
    · exact S.four_lower dual U z a ha
    · exact S.four_lower dual U z b hb
    · exact S.four_lower dual U z c hc
    · exact wrong_three S law U z ij.symm ik.symm ha
    · exact wrong_three S law U z ij jk.symm hb
    · exact wrong_three S law U z ik jk hc
  next =>
    have perm : (central z && central (U a) && central (U b) && central (U c)) = centralExtension U z := by
      fin_cases i <;> simp [a,b,c,centralExtension] <;> generalize central z = t <;> generalize central (U 0) = p <;> generalize central (U 1) = q <;> generalize central (U 2) = r <;> cases t <;> cases p <;> cases q <;> cases r <;> rfl
    rw [perm]
    have h := local_slack S dual U z
    by_cases large : 6 < portSum (0,false) (fill s U) z <;> by_cases co : centralExtension U z=true <;>
      simp [localLower,large,co] at h ⊢ <;> omega

theorem low_sound (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    (i : Fin 3) (U : Row n m) : low s (entries i U) ≤ S.price U := by
  simp only [low,max_le_iff]
  exact ⟨⟨test_sound S dual law _ _ _,test_sound S dual law _ _ _⟩,test_sound S dual law _ _ _,test_sound S dual law _ _ _⟩

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
