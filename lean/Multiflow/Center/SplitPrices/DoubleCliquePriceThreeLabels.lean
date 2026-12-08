import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeShaving
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeOrientation
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
open PriceFour (price)
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

/-- If no slack-two potential prices this edge four, all slack-two
potentials pricing it three agree on its ordered pair of physical labels. -/
theorem ordered_labels {n m : ℕ} (B : CenterCase n m centerOrigin) (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (bound : LocalBound B e)
    (f g : Pinned B.G) (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (hg : pinnedCost B.c g = terminalCeiling B.G B.c + 1) (pf : price f e = 3) (pg : price g e = 3) :
    (f.val (B.G.edge e).1, f.val (B.G.edge e).2) =
      (g.val (B.G.edge e).1, g.val (B.G.edge e).2) := by
  obtain ⟨F,feas,sat,cap⟩ := saturated_stock B dual e ord bound
  obtain ⟨load,geoF⟩ := tight_stock B e F feas sat cap f hf pf
  obtain ⟨_,geoG⟩ := tight_stock B e F feas sat cap g hg pg
  obtain ⟨p,a,mem,pos,used⟩ := positive_use F e (by rw [load]; norm_num)
  by_contra ne
  have incompatible := meet_price_of_different_labels f g p e used (sat.2 _ mem pos) pf pg
    (geoF _ mem pos) (geoG _ mem pos) ne
  change price (SitePrice.pinMeet f g) e = 2 at incompatible
  rcases meet_price B e ord bound f g hf hg pf pg with h|h <;> omega

end Multiflow.DoubleClique.Island.PriceThree
