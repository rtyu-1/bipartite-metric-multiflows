import Multiflow.Center.SplitPrices.DoubleCliquePriceFourHeavyOpposite

/-! The two ordinary side legs at an ordinary price-four edge already
have price zero in the original pin. A positive side leg could itself
serve as the donor, retaining its positive price in a heavy stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open CenterSplit
open private price_arm ordinary_ends from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private theorem ordinary_arm {x : Fin B.G.nV} (D : FourFork B.G B.c x) (i : FourPorts)
    (o : CutParity.Ordinary B.G (D.neighbor i)) : IsOrdinaryEdge B.G (D.arm i) := by
  rcases D.joined i with h|h <;> rw [IsOrdinaryEdge,h]
  · exact ⟨D.ordinary,o⟩
  · exact ⟨o,D.ordinary⟩

/-- Any other ordinary edge at this endpoint has price zero in the
specified original pin, including a fork at its unique four-edge. -/
theorem original_side_zero (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (i j : FourPorts) (ne : j ≠ i) (four : price f (D.arm i) = 4)
    (oi : CutParity.Ordinary B.G (D.neighbor i)) (oj : CutParity.Ordinary B.G (D.neighbor j)) :
    price f (D.arm j) = 0 := by
  by_contra! nz
  have pos : 0 < price f (D.arm j) := Nat.pos_of_ne_zero nz
  obtain ⟨g,F,_,gfour,bound,_,_,valid,sat,heavy,geo⟩ :=
    heavy_stock_for B (dual _) (D.arm i) (ordinary_arm B D i oi) f slack four (D.arm j)
      (D.arm.injective.ne ne) (ordinary_arm B D j oj) pos
  obtain ⟨h,t,arm,_,_,rest⟩ := heavy_gate B dual D g F valid sat geo i gfour heavy oi
  have diff : j ≠ h := by rintro rfl; exact oj t arm
  have zero := (rest j diff ne).1
  omega

/-- In the physical fork at either end of the four-edge there is one
opposite-color true terminal arm. The two remaining neighbors are ordinary
and carry exactly the same label as the endpoint in the original pin. -/
theorem original_gate (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (i : FourPorts)
    (four : price f (D.arm i) = 4) (oi : CutParity.Ordinary B.G (D.neighbor i)) :
    ∃ (s r t : Terminal n m) (h : FourPorts), f.val x = natural s ∧
      f.val (D.neighbor i) = natural r ∧ dist s r = 2 ∧ D.neighbor h = B.G.terminal t ∧
      dist s t = 1 ∧ h ≠ i ∧ (∀ j, j ≠ h → CutParity.Ordinary B.G (D.neighbor j)) ∧
      ∀ j, j ≠ h → j ≠ i → price f (D.arm j) = 0 ∧ f.val (D.neighbor j) = natural s := by
  have oe := ordinary_arm B D i oi
  obtain ⟨g,F,_,gfour,_,_,valid,sat,heavy,geo⟩ := heavy_stock B (dual _) _ oe f slack four
  obtain ⟨h,t,arm,hi,rest,_⟩ := heavy_gate B dual D g F valid sat geo i gfour heavy oi
  obtain ⟨s,r,left,right,pair⟩ := natural_pair (show siteDist (f.val x) (f.val (D.neighbor i)) = 4 by
    rwa [← price_arm])
  have link : B.G.Joins (D.arm h) x (B.G.terminal t) := arm ▸ D.joined h
  have opp : dist s t = 1 := by
    rcases D.joined i with eq|eq
    · have facts := opposite_arms B dual _ oe f slack four s r (by simpa [eq] using left) (by simpa [eq] using right)
      exact facts.1 _ _ (by simpa [eq] using link)
    · have facts := opposite_arms B dual _ oe f slack four r s (by simpa [eq] using right) (by simpa [eq] using left)
      exact facts.2 _ _ (by simpa [eq] using link)
  refine ⟨s,r,t,h,left,right,pair,arm,opp,hi,rest,?_⟩
  intro j jh ji
  have zero := original_side_zero B dual D f slack i j ji four oi (rest j jh)
  refine ⟨zero,?_⟩
  rw [price_arm] at zero
  exact ((siteDist_eq_zero _ _).mp zero).symm.trans left

/-- In an original pin every ordinary edge adjacent to a price-four
ordinary edge has price zero, unless it is the very same physical edge. -/
theorem adjacent_zero (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    {e j : Fin B.G.nE} (ne : j ≠ e) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (four : price f e = 4) {x y z : Fin B.G.nV} (atE : B.G.Joins e x y) (atJ : B.G.Joins j x z) :
    price f j = 0 := by
  obtain ⟨s,_,_,_,_⟩ := natural_pair four
  have ox := (ordinary_ends oe atE).1
  have loops := B.loopScan (by decide) dual s x ox
  obtain ⟨D,first,second⟩ := fourFork_starting_at B.normal ox loops e j ne.symm
    (by rw [B.one]; decide) (by rw [B.one]; decide) (incident atE) (incident atJ)
  have ord (i : FourPorts) (h : IsOrdinaryEdge B.G (D.arm i)) := (ordinary_ends h (D.joined i)).2
  have zero := original_side_zero B dual D f slack (0,false) (0,true) (by decide)
    (by rwa [first]) (ord _ (by rwa [first])) (ord _ (by rwa [second]))
  rwa [second] at zero

end
end Multiflow.DoubleClique.Island.PriceFour
