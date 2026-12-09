import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeOwnerSegment
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialQuiet
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeUnownedGate
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorOwnership

/-! In an original slack-two pin the natural end of each three-edge
has the arm to its own root. Every other ordinary edge has price at most
one, and the ordered pair of labels is fixed across all such pins. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
open CenterSplit
open PriceFour (price)
open private ordinary_ends price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open ExteriorPrice
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem root_arm (dual : ∀ H : Network n m, PinnedDuality H) {e : Fin B.G.nE}
    (oe : IsOrdinaryEdge B.G e) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {u w : Fin B.G.nV} {s t : Terminal n m} (edge : B.G.Joins e u w) (pair : RootPair (f.val u) (f.val w) s t) :
    ∃ k, B.G.Joins k u (B.G.terminal s) := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨D,b,main,far,arm,sb,ord1,ord3,z1,z3,zero⟩ := standard_unowned dual e oe f slack edge pair absent
  have root : RootPair (f.val u) (f.val ((ports D).neighbor 0)) s t := far ▸ pair
  have ordinary0 : CutParity.Ordinary B.G ((ports D).neighbor 0) := far ▸ (ordinary_ends oe edge).2
  have ord (j : Fin 4) (ne : j≠2) : CutParity.Ordinary B.G ((ports D).neighbor j) := by
    fin_cases j
    · exact ordinary0
    · exact ord1
    · contradiction
    · exact ord3
  have three : price f ((ports D).edge 0)=3 := (price_arm D f (slot 0)).trans root.price_three
  have cz (g : Pinned B.G) (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1) (g3 : price g ((ports D).edge 0)=3) :=
    zero g gs (main ▸ g3)
  obtain ⟨F,valid,sat,caps,_⟩ := initial_shave_at dual D (slot 0) (slot 1) (slot 3)
    (by decide) (by decide) (by decide) ordinary0 ord1 ord3 f slack three cz
  exact owner_segment B dual D f slack root arm sb z1 z3 ord ⟨F,valid,sat,caps⟩
    (initial_quiet B dual D f slack root arm sb z1 z3 ord cz)

theorem ownership (dual : ∀ H : Network n m, PinnedDuality H) : NaturalOwnership B := by
  intro f slack e oe three u w edge s naturalEnd
  have d : siteDist (f.val u) (f.val w)=3 := by
    rcases edge with h|h <;> simp only [price,h] at three
    · exact three
    · exact (siteDist_symm _ _).trans three
  obtain ⟨a,b,h|h⟩ := orient_three _ _ d
  · have eq := PriceFour.roots_equal (h.natural_end.symm.trans naturalEnd)
    exact eq ▸ root_arm B dual oe f slack edge h
  · have pos := h.midpoint_positive s
    rw [naturalEnd,(siteDist_eq_zero _ _).mpr rfl] at pos
    omega

theorem other_le_one (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (e j : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j) (three : price f e=3) (ne : e≠j) :
    price f j≤1 := (ownership B dual).other_le_one B dual f slack e j oe oj three ne

theorem exterior_three_owner (dual : ∀ H : Network n m, PinnedDuality H) : ThreeOwner B :=
  (ownership B dual).threeOwner B dual

end Multiflow.DoubleClique.Island.PriceThree
