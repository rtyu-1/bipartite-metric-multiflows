import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
import Multiflow.Center.Configuration.DoubleCliqueNoPriceFour

/-! Restoring a star on an actual minimum exterior extension produces a
pin on the original graph. An ordinary port of doubled price four then
forces at least four units of doubled slack for this trial. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice

open CutParity
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private index_ord from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
variable (D : FourFork B.G B.c v)

/-- This applies to any realizable exterior profile, regardless of the
labels or physical roles of the other three ports. -/
theorem profile_four_lower (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Profile D) (z : Site n m) (i : FourPorts)
    (ordinary : Ordinary B.G (D.neighbor i)) (four : siteDist z (U.val i)=4) :
    4 ≤ cost D U + star U.val z := by
  let f := D.atSite (minimizingPin D U) z
  have lab := congrFun (minimizing_labels D U) i
  change (minimizingPin D U).val (D.neighbor i)=U.val i at lab
  have atPort : f.val (D.neighbor i)=U.val i := by
    simpa [f,FourFork.atSite,D.away] using lab
  have fee : PriceFour.price f (D.arm i)=4 := by
    rw [price_arm,D.atSite_here,atPort,four]
  have notCenter : z≠.center := by
    rintro rfl
    cases h : U.val i <;> simp [h,siteDist] at four
  have base := noncentral_lower D U z (Or.inl notCenter)
  obtain ⟨k,even⟩ := integral_slack D U z
  have lower : (1 : ℤ) ≤ k := by
    exact_mod_cast (show (1:ℝ) ≤ k by linarith only [base,even])
  have ne : k≠1 := by
    rintro rfl
    have ext := extension_price D U z
    have slack : pinnedCost B.c f=terminalCeiling B.G B.c+1 := by
      change _ = 2 * (pinnedCost B.c f-terminalCeiling B.G B.c) at ext
      norm_num at even
      linarith only [ext,even]
    exact B.no_price_four dual f slack _ (index_ord D i ordinary) fee
  have two : (2:ℤ) ≤ k := by omega
  have two' : (2:ℝ) ≤ k := by exact_mod_cast two
  linarith only [even,two']

namespace SingleArm
variable {D} {s : Terminal n m}
open private other filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate

/-- A single-arm row obeys the strengthened price-four bound at every
ordinary entry and every trial site. -/
theorem four_lower (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Row n m) (z : Site n m) (i : Fin 3) (four : siteDist z (U i)=4) :
    4 ≤ S.price U + (star (fill s U) z : ℤ) := by
  have fee : siteDist z ((S.profileOf U).val (port i))=4 := by
    change siteDist z (fill s U (port i))=4
    rwa [filled]
  have bound := profile_four_lower D dual (S.profileOf U) z (port i) (S.ordinary _ (other i)) fee
  change 4 ≤ cost D (S.profileOf U) + (star (fill s U) z : ℝ) at bound
  rw [← S.cast_price U] at bound
  exact_mod_cast bound

/-- Restricting the row alphabet to any subset of the two terminal banks
preserves the lower bound for every included trial. -/
theorem four_lower_relabel {a b : ℕ} (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Fin a ↪ Fin n) (g : Fin b ↪ Fin m) (r : Terminal a b) (root : SitePrice.renameTerminal f g r=s)
    (U : Row a b) (z : Site a b) (i : Fin 3) (four : siteDist z (U i)=4) :
    4 ≤ (S.price ∘ renameRow f g) U + (star (fill r U) z : ℤ) := by
  subst s
  have bound := S.four_lower dual (renameRow f g U) (SitePrice.relabel f g z) i
    (by simpa [renameRow] using four)
  simpa [star,fill_relabel] using bound

end SingleArm
end Multiflow.DoubleClique.Island.ExteriorPrice
