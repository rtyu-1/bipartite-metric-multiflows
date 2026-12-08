import Multiflow.Center.SplitPrices.DoubleCliquePriceFourGatesExist
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerJointVisits
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeLabels

/-! No original slack-two pin can give an ordinary edge doubled price
four. Both endpoint arguments use the same original saturated stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
open PriceFour (price)
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem CenterCase.no_price_four (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) : price f e ≠ 4 := by
  intro four
  obtain ⟨P⟩ := PriceFour.exists_paired_gates B dual e oe f slack four
  exact P.exclude_price_four dual oe f slack four

theorem CenterCase.third_capacity (dual : ∀ H : Network n m, PinnedDuality H)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e ≤ 1/3 := by
  obtain ⟨F,valid,sat,caps⟩ := PriceThree.saturated_stock B (dual _) e oe
    (fun g hg => B.no_price_four dual g hg e oe)
  exact ⟨F,valid,sat,by have h := caps e; norm_num [PriceThree.capacity,B.one] at h ⊢; linarith⟩

theorem CenterCase.price_three_labels (dual : ∀ H : Network n m, PinnedDuality H)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (f g : Pinned B.G)
    (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (hg : pinnedCost B.c g = terminalCeiling B.G B.c + 1)
    (pf : price f e = 3) (pg : price g e = 3) :
    (f.val (B.G.edge e).1,f.val (B.G.edge e).2) = (g.val (B.G.edge e).1,g.val (B.G.edge e).2) :=
  PriceThree.ordered_labels B (dual _) e oe (fun h hs => B.no_price_four dual h hs e oe) f g hf hg pf pg

end Multiflow.DoubleClique.Island
