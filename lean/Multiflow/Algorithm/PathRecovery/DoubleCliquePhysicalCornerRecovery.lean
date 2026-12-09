import Multiflow.Center.SplitPrices.DoubleCliquePriceFourCornerTurns
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerStocks
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners

/-! The original slack-one pin at a four-edge supplies two actual stocks
on the same four-shortcut graph with the opposite biased capacities. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open Finset CenterSplit PriceFour PriceFour.Mixed
open private shave sum_pay from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

/-- Tightness for the original pin survives any further reductions once
a saturated stock uses at most one half on the price-four edge. -/
theorem tight_at_half (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c+1)
    (e : Fin B.G.nE) (four : PriceFour.price f e=4) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (cap : load F e ≤ 1/2) :
    load F e = 1/2 ∧ ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst := by
  let δ := shave (G:=B.G) e (1/2)
  have eq : ShavingRegion.charge B δ f = 1 := by rw [sum_pay,four]; norm_num
  have bounds (j) : load F j ≤ (B.c j : ℝ)-δ j := by
    by_cases h : j=e
    · subst j; norm_num [δ,shave,B.one]; linarith only [cap]
    · simpa [δ,shave,h] using feas.2 j
  obtain ⟨geo,paid⟩ := ShavingRegion.tight_routes B δ f F slack eq feas sat bounds
  have high : 0 < lengthOf f.val e := by change 0 < (PriceFour.price f e : ℝ)/2; rw [four]; norm_num
  refine ⟨?_,geo⟩
  have h := paid e high
  norm_num [δ,shave,B.one] at h
  exact h

/-- The arguments of `two_biases` follow on the physical corner graph
from the original price-four obstruction, with no corner stocks as inputs. -/
theorem original_bias_stocks (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (four : PriceFour.price f (D.arm (0,false)) = 4)
    (ordinary : CutParity.Ordinary B.G (D.neighbor (0,false)))
    (t : Terminal n m) (arm : D.neighbor (1,false) = B.G.terminal t) :
    ∃ F H : Stock (network D), (∀ z ∈ F, 0 ≤ z.2) ∧ (∀ z ∈ H, 0 ≤ z.2) ∧
      (∀ e, load F e ≤ biased D (1/2) e) ∧ (∀ e, load H e ≤ otherBias D (1/2) e) ∧
      terminalCeiling B.G B.c ≤ value F ∧ terminalCeiling B.G B.c ≤ value H := by
  obtain ⟨s,r,u,h,center,far,rs,harm,omp,_,rest,_⟩ := original_gate B dual D f slack (0,false) four ordinary
  have hi : (1,false) = h := by
    by_contra ne
    exact rest (1,false) ne t arm
  have ut : u=t := B.G.terminal_injective (harm.symm.trans (hi ▸ arm))
  subst u
  have o1 := rest (0,true) (by rw [← hi]; decide)
  have o3 := rest (1,true) (by rw [← hi]; decide)
  obtain ⟨U,fu,su,ce,cz⟩ := half_corner D dual f slack (0,false) (0,true) (by decide) four ordinary o1
  obtain ⟨V,fv,sv,de,dz⟩ := half_corner D dual f slack (0,false) (1,true) (by decide) four ordinary o3
  obtain ⟨hu,gu⟩ := tight_at_half B f slack _ four U fu su ce
  obtain ⟨hv,gv⟩ := tight_at_half B f slack _ four V fv sv de
  obtain ⟨uRoute,u01,u03,u21,u23⟩ := corner_turns_first B dual D f U fu su gu s r t center far arm rs omp hu cz
  obtain ⟨vRoute,v01,v03,v21,v23⟩ := corner_turns_second B dual D f V fv sv gv s r t center far arm rs omp hv dz
  obtain ⟨F,nnF,capF,topF⟩ := stock_of_turn_masses D B.one (dual _) V fv vRoute
    (1/2) (1/2) 0 (1/2) v01.le v23.le v03.le v21.le
  obtain ⟨H,nnH,capH,topH⟩ := stock_of_turn_masses D B.one (dual _) U fu uRoute
    0 (1/2) (1/2) (1/2) u01.le u23.le u03.le u21.le
  exact ⟨F,H,nnF,nnH,capF,capH,((ceiling_iff_saturated fv).mpr sv).symm.le.trans topF,
    ((ceiling_iff_saturated fu).mpr su).symm.le.trans topH⟩

end
end Multiflow.DoubleClique.Island.PhysicalCorner
