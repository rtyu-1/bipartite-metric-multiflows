import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorParity
import Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird

/-! Exterior lower bounds on a physical single-arm star. Restoring a
star at any site gives an even slack. Shaving all three ordinary ports
raises this slack to at least four if their total price exceeds six. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open scoped Classical
open CutParity Finset
open private interchange value_le_weighted from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} (D : FourFork B.G B.c w)

def portSum (i : FourPorts) (U : FourPorts → Site n m) (z : Site n m) : ℕ :=
  ∑ j ∈ univ.erase i, siteDist z (U j)

theorem integral_slack (U : Profile D) (z : Site n m) :
    ∃ k : ℤ, cost D U + star U.val z = 2 * (k : ℝ) := by
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler B.c
    (fun v hv => by rw [B.normal.2 v hv]; decide) (D.atSite (minimizingPin D U) z)
  let q := ∑ t, degree B.G B.c (B.G.terminal t)
  have hq : terminalCeiling B.G B.c = (q : ℝ) := by simp [terminalCeiling,q]
  refine ⟨(k:ℤ)-q,?_⟩
  rw [extension_price,hk,hq]
  push_cast
  ring

/-- An assignment with a noncentral neighbor profile or star center
has normalized slack at least two. -/
theorem noncentral_lower (U : Profile D) (z : Site n m)
    (h : z ≠ .center ∨ U ≠ profile D (SaturatedCenter.pin B.G)) :
    2 ≤ cost D U + star U.val z := by
  have ne : D.atSite (minimizingPin D U) z ≠ SaturatedCenter.pin B.G := by
    intro eq
    have atv (y) := congrFun (congrArg Subtype.val eq) y
    rcases h with hz|hu
    · exact hz ((D.atSite_here ..).symm.trans ((atv w).trans (SaturatedCenter.pin_ordinary D.ordinary)))
    · apply hu
      apply Subtype.ext
      funext i
      have e := atv (D.neighbor i)
      simpa [FourFork.atSite,D.away,← minimizing_labels D U,labels,profile] using e
  simpa [ne] using star_lower D U z

theorem spare_lower (i : FourPorts) (s : Terminal n m) (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → Ordinary B.G (D.neighbor j)) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Profile D) (z : Site n m) :
    (portSum i U.val z : ℝ) ≤ 3 * (cost D U + star U.val z) := by
  let f := D.atSite (minimizingPin D U) z
  let S := univ.erase i
  obtain ⟨F,hF,sat,cap⟩ := B.one_arm_third_stock D i s own ordinary dual
  have adm := pinned_admissible f.val f.property
  have lower := value_le_weighted adm F hF.1
  rw [interchange,(ceiling_iff_saturated hF).mpr sat] at lower
  have paid := lower.trans (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (cap e) (adm.1 e)))
  rw [D.partial_price] at paid
  have sumEq : (portSum i U.val z : ℝ) = 2 * D.selectedScore S f := by
    unfold portSum FourFork.selectedScore
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.atSite_arm]
    have label := congrFun (minimizing_labels D U) j
    change (minimizingPin D U).val (D.neighbor j) = U.val j at label
    rw [label]
    ring
  rw [extension_price]
  change _ ≤ 3 * (2 * (pinnedCost B.c f - _))
  linarith only [sumEq,paid]

/-- A doubled total price above six rules out every slack-two extension. -/
theorem spare_four (i : FourPorts) (s : Terminal n m) (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → Ordinary B.G (D.neighbor j)) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Profile D) (z : Site n m) (large : 6 < portSum i U.val z) :
    4 ≤ cost D U + star U.val z := by
  obtain ⟨k,hk⟩ := integral_slack D U z
  have cap := spare_lower D i s own ordinary dual U z
  have hi : (6:ℝ) < portSum i U.val z := by exact_mod_cast large
  have more : (1:ℝ) < (k:ℝ) := by linarith
  have two : (2:ℤ) ≤ k := by exact Int.add_one_le_of_lt (by exact_mod_cast more : (1:ℤ) < k)
  have two' : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast two
  linarith

end
end Multiflow.DoubleClique.Island.ExteriorPrice
