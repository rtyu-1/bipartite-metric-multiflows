import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourOpposite
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourDonor

/-! Every terminal arm at either endpoint of an ordinary price-four
edge in an original pin of cost one above the ceiling has the opposite
color to the endpoint label. The donor stock only has to put more than
half a unit on the ordinary edge. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open CenterSplit
open private ordinary_ends from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private theorem opposite_at_heavy (dual : ∀ H : Network n m, PinnedDuality H)
    {x y : Fin B.G.nV} {e : Fin B.G.nE} (ord : IsOrdinaryEdge B.G e)
    (edge : B.G.Joins e x y) (g : Pinned B.G) (four : price g e = 4)
    (s : Terminal n m) (root : g.val x = natural s)
    (exclude : ¬ ∃ j, B.G.Joins j x (B.G.terminal s))
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (heavy : 1/2 < load F e)
    (geo : ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst)
    (j : Fin B.G.nE) (r : Terminal n m) (arm : B.G.Joins j x (B.G.terminal r)) :
    dist s r = 1 := by
  have different : s ≠ r := by rintro rfl; exact exclude ⟨j,arm⟩
  have notTwo : dist s r ≠ 2 := by
    intro same
    have jfour : price g j = 4 := by
      have lab : siteDist (g.val x) (g.val (B.G.terminal r)) = 4 := by
        rw [root,g.property,natural_distance,same]
      rcases arm with h|h <;> simpa only [price,h,siteDist_symm] using lab
    have endAt : (B.G.edge j).1 = B.G.terminal r ∨ (B.G.edge j).2 = B.G.terminal r := by
      rcases arm with h|h <;> simp [h]
    have jfull : load F j = 1 := by
      simpa [B.one] using incident_full_of_terminalLoad valid r (sat.1 r) j endAt
    have ne : j ≠ e := by
      rintro rfl
      exact (ordinary_ends ord arm).2 r rfl
    have ox := (ordinary_ends ord edge).1
    have loops := B.loopScan (by decide) dual s x ox
    obtain ⟨D,ei,ej⟩ := fourFork_starting_at B.normal ox loops e j ne.symm
      (by rw [B.one]; decide) (by rw [B.one]; decide) (incident edge) (incident arm)
    have cap := joint_load_le B dual D g F valid sat geo (i := (0,false)) (j := (0,true))
      (by decide) (by rwa [ei]) (by rwa [ej])
    rw [ei,ej,jfull] at cap
    linarith
  cases s <;> cases r <;> simp_all [dist]

/-- Every true arm at either endpoint leads to a terminal at distance one
from that endpoint's natural label, even when this is the only ordinary
edge of price four in the pin. -/
theorem opposite_arms (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (ord : IsOrdinaryEdge B.G e) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4)
    (s t : Terminal n m) (left : f.val (B.G.edge e).1 = natural s)
    (right : f.val (B.G.edge e).2 = natural t) :
    (∀ j r, B.G.Joins j (B.G.edge e).1 (B.G.terminal r) → dist s r = 1) ∧
    (∀ j r, B.G.Joins j (B.G.edge e).2 (B.G.terminal r) → dist t r = 1) := by
  obtain ⟨g,F,_,gfour,l,r,valid,sat,heavy,geo⟩ := heavy_stock B (dual _) e ord f slack four
  obtain ⟨nl,nr⟩ := no_owner B dual e ord f slack four s t left right
  exact ⟨opposite_at_heavy B dual ord (Or.inl (Prod.eta _).symm) g gfour s
    (l.trans left) nl F valid sat heavy geo,
    opposite_at_heavy B dual ord (Or.inr (Prod.eta _).symm) g gfour t
      (r.trans right) nr F valid sat heavy geo⟩

end
end Multiflow.DoubleClique.Island.PriceFour
