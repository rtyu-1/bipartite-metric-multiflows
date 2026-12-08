import Multiflow.Center.SplitPrices.DoubleCliqueThreePriceBudget
import Multiflow.Model.Duality.DoubleCliqueRealPriceSegment

/-! A price-three edge with its own true arm can have a companion of
price at least two only if some slack-two pin prices both edges three. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset ShavingRegion
open PriceFour (price)
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem owner_forces_pair (dual : ∀ H : Network n m, PinnedDuality H)
    (e j : Fin B.G.nE) (ne : e ≠ j) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (three : price f e = 3) (other : 2 ≤ price f j) {u w : Fin B.G.nV}
    (atE : B.G.Joins e u w) (s : Terminal n m) (naturalEnd : f.val u = natural s)
    (arm : ∃ k, B.G.Joins k u (B.G.terminal s)) :
    ∃ g : Pinned B.G, pinnedCost B.c g = terminalCeiling B.G B.c + 1 ∧ price g e = 3 ∧ price g j = 3 := by
  classical
  by_contra! no
  have sep (g : Pinned B.G) (gs : pinnedCost B.c g = terminalCeiling B.G B.c + 1) :
      ¬(price g e = 3 ∧ price g j = 3) := fun h => no g gs h.1 h.2
  have pj : price f j = 2 := by
    have h := B.price_at_most_three dual f slack j oj
    have diff := no f slack three
    omega
  obtain ⟨F,valid,sat,ce,cj⟩ := (B.two_fifths_iff dual e j ne oe oj).mpr sep
  let δ (k : Fin B.G.nE) : ℝ := (if k=e then 2/5 else 0) + (if k=j then 2/5 else 0)
  have paid : loss B.G δ f = pinnedCost B.c f - terminalCeiling B.G B.c := by
    simp [loss,δ,mul_add,mul_ite,Finset.sum_add_distrib,slack]
    change ((price f e : ℝ)/2)*(2/5) + ((price f j : ℝ)/2)*(2/5) = _
    rw [three,pj]; push_cast; ring
  have caps k : load F k ≤ (B.c k : ℝ) - δ k := by
    by_cases a : k=e
    · subst k; norm_num [δ,ne,B.one]; linarith
    by_cases b : k=j
    · subst k; norm_num [δ,ne.symm,B.one]; linarith
    simpa [δ,a,b] using valid.2 k
  obtain ⟨geo,full⟩ := saturated_geodesics B.G B.c δ F valid sat caps f paid
  have pos : 0 < lengthOf f.val e := by change 0 < (price f e : ℝ)/2; rw [three]; norm_num
  have eq := full e pos
  have heavy : 1/2 < load F e := by norm_num [B.one,δ,ne] at eq; linarith
  have ends : CutParity.Ordinary B.G u ∧ CutParity.Ordinary B.G w := by
    rcases atE with h|h <;> rw [IsOrdinaryEdge,h] at oe
    · exact oe
    · exact oe.symm
  have long : 3 ≤ siteDist (f.val u) (f.val w) := by
    rcases atE with h|h <;> simp only [price,h] at three
    · omega
    · exact (three.symm.trans (siteDist_symm _ _)).le
  exact (B.no_own_arm_at_heavy_long dual ends.1 ends.2 e atE f s naturalEnd long F valid sat geo heavy) arm

end
end Multiflow.DoubleClique.Island.PriceThree
