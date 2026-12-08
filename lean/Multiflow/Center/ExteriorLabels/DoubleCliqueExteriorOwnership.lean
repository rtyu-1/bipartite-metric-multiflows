import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeOwned
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeOwner

/-! The physical owner-arm assertion alone supplies both local price-three
conditions used by the exterior table, even at the midpoint end. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open PriceThree
open PriceFour (price)
open private ordinary_arm from Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

/-- Whenever a slack-two pin labels a three-edge endpoint by a natural
root, the original network joins that endpoint to the specified root. -/
def NaturalOwnership : Prop :=
  ∀ (f : Pinned B.G), pinnedCost B.c f = terminalCeiling B.G B.c + 1 →
    ∀ (e : Fin B.G.nE), IsOrdinaryEdge B.G e → price f e = 3 →
      ∀ u w, B.G.Joins e u w → ∀ s : Terminal n m, f.val u = natural s →
        ∃ k, B.G.Joins k u (B.G.terminal s)

/-- Under natural ownership an ordinary three-edge controls every other
ordinary edge of the graph, including edges far from either endpoint. -/
theorem NaturalOwnership.other_le_one (owns : NaturalOwnership B)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (e j : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (three : price f e = 3) (ne : e ≠ j) : price f j ≤ 1 := by
  obtain ⟨s,t,h|h⟩ := orient_three _ _ three
  · have edge : B.G.Joins e (B.G.edge e).1 (B.G.edge e).2 := Or.inl (Prod.eta _).symm
    exact owned_dominates B dual oe slack three edge h.natural_end
      (owns f slack e oe three _ _ edge s h.natural_end) j ne oj
  · have edge : B.G.Joins e (B.G.edge e).2 (B.G.edge e).1 := Or.inr (Prod.eta _).symm
    exact owned_dominates B dual oe slack three edge h.natural_end
      (owns f slack e oe three _ _ edge s h.natural_end) j ne oj

theorem NaturalOwnership.threeOwner (owns : NaturalOwnership B) (dual : ∀ H : Network n m, PinnedDuality H) :
    ThreeOwner B := by
  intro f slack v D i ord three
  have oe := ordinary_arm B D i ord
  constructor
  · intro j ne oj
    exact owns.other_le_one B dual f slack _ _ oe (ordinary_arm B D j oj) three (D.arm.injective.ne ne.symm)
  · intro s root
    obtain ⟨k,join⟩ := owns f slack _ oe three v _ (D.joined i) s root
    obtain ⟨h,eq⟩ := D.cover k (by rw [B.one]; decide) (incident join)
    exact ⟨h,neighbor_unique (D.joined h) (eq ▸ join)⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
