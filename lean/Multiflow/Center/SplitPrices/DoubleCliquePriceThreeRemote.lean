import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeRoutes

/-! Shaving one three-edge leaves every other positively priced edge
full in the same original stock. At each other three-edge the two
physical tail costs are ordered zero and one by its natural end. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open PriceFour (price)
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

structure Witness (f : Pinned B.G) (e : Fin B.G.nE) where
  stock : Stock B.G
  feasible : Feasible B.G B.c stock
  saturated : SaturatedPairing B.G B.c stock
  third : load stock e=1/3
  full : ∀ j, j≠e → 0<price f j → load stock j=1
  geodesic : ∀ z∈stock, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst

theorem remote_stock (dual : PinnedDuality B.G) (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e)
    (bound : LocalBound B e) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    (three : price f e=3) : Nonempty (Witness B f e) := by
  obtain ⟨F,valid,sat,caps⟩ := saturated_stock B dual e oe bound
  obtain ⟨third,geo⟩ := tight_stock B e F valid sat caps f slack three
  have exactFee : value F=SitePrice.fee (capacity B.c e) f :=
    ((ceiling_iff_saturated valid).mpr sat).trans (tight_of_three B e f slack three).symm
  refine ⟨⟨F,valid,sat,third,?_,geo⟩⟩
  intro j ne pos
  have v : 0<lengthOf f.val j := by change 0<(price f j:ℝ)/2; positivity
  have used : load F j=capacity B.c e j := by
    apply (caps j).antisymm
    by_contra! strict
    exact v.ne' (zero_price_of_slack _ (pinned_admissible f.val f.property) F valid.1 _ caps exactFee strict)
  simpa [capacity,ne,B.one] using used

/-- The same stock gives a single ordered pair of true roots for all
positive traversals at each three-edge, including the shaved edge. -/
theorem Witness.root_tails {B : CenterCase n m centerOrigin} {f : Pinned B.G} {e : Fin B.G.nE}
    (W : Witness B f e) (j : Fin B.G.nE) (three : price f j=3) :
    ∃ x y s t, B.G.Joins j x y ∧ RootPair (f.val x) (f.val y) s t ∧
      ∀ z ∈ W.stock, 0<z.2 → z.1.uses j=true →
        Traversal f j x y s t z.1 0 1 ∨ Traversal f j y x t s z.1 1 0 := by
  obtain ⟨s,t,forward|reverse⟩ := orient_three _ _ three
  · have jn : B.G.Joins j (B.G.edge j).1 (B.G.edge j).2 := Or.inl (Prod.eta _).symm
    exact ⟨_,_,s,t,jn,forward,fun z mem pos hit => rooted_traversal f jn forward z.1 hit
      (W.saturated.2 _ mem pos) (W.geodesic _ mem pos)⟩
  · have jn : B.G.Joins j (B.G.edge j).2 (B.G.edge j).1 := Or.inr (Prod.eta _).symm
    exact ⟨_,_,s,t,jn,reverse,fun z mem pos hit => rooted_traversal f jn reverse z.1 hit
      (W.saturated.2 _ mem pos) (W.geodesic _ mem pos)⟩

end
end Multiflow.DoubleClique.Island.PriceThree
