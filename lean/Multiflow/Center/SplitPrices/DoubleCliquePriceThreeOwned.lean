import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCompanion
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeRemote

/-! If the natural end of a three-price edge has its own physical
terminal arm, every other ordinary edge has price at most one. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
open PriceFour (price)
open private ordinary_ends from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem owned_dominates (dual : ∀ H : Network n m, PinnedDuality H)
    {e : Fin B.G.nE} (oe : IsOrdinaryEdge B.G e) {f : Pinned B.G}
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (three : price f e = 3)
    {u w : Fin B.G.nV} (edge : B.G.Joins e u w) {s : Terminal n m} (root : f.val u = natural s)
    (arm : ∃ k, B.G.Joins k u (B.G.terminal s)) (j : Fin B.G.nE) (ne : e ≠ j)
    (oj : IsOrdinaryEdge B.G j) : price f j ≤ 1 := by
  by_contra! high
  obtain ⟨g,gs,ge,gj⟩ := owner_forces_pair B dual e j ne oe oj f slack three high edge s root arm
  have labels := B.price_three_labels dual e oe f g slack gs three ge
  have same : g.val u = natural s := by
    rcases edge with h|h
    · rw [h] at labels
      exact (congrArg Prod.fst labels).symm.trans root
    · rw [h] at labels
      exact (congrArg Prod.snd labels).symm.trans root
  obtain ⟨W⟩ := remote_stock B (dual _) j oj (fun p hp => B.no_price_four dual p hp j oj) g gs gj
  have full := W.full e ne (by omega)
  have long : 3 ≤ siteDist (g.val u) (g.val w) := by
    rcases edge with h|h <;> simp only [price,h] at ge
    · omega
    · exact (ge.symm.trans (siteDist_symm _ _)).le
  obtain ⟨ou,ow⟩ := ordinary_ends oe edge
  exact (B.no_own_arm_at_heavy_long dual ou ow e edge g s same long W.stock W.feasible
    W.saturated W.geodesic (by rw [full]; norm_num)) arm

end Multiflow.DoubleClique.Island.PriceThree
