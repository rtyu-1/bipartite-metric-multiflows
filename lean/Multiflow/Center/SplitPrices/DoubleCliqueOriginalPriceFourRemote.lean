import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour

/-! If the same original slack-one potential has two ordinary edges of
price four, shaving either leaves the other fully occupied in its own
root pair, with neither endpoint admitting the physical arm to its pin. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open Finset
open scoped Classical
variable {n m : ℕ} {G : Network n m}

theorem excludes_other_positive (f : Pinned G) (p : Route G) {e k : Fin G.nE}
    (ne : e ≠ k) (used : p.uses e = true) (four : price f e = 4) (pos : 0 < price f k)
    (geo : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) : p.uses k = false := by
  by_contra! notFalse
  have uses : p.uses k = true := by cases h : p.uses k <;> simp_all
  have pair : (∑ j ∈ ({e,k} : Finset (Fin G.nE)), if p.uses j then lengthOf f.val j else 0) ≤
      pathLength (lengthOf f.val) p := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    split <;> first | exact (pinned_admissible f.val f.property).1 j | exact le_rfl
  simp only [sum_pair ne,used,uses,if_pos rfl,geo] at pair
  have small : dist p.src p.dst ≤ 2 := by
    rcases p.src with a|a <;> rcases p.dst with b|b <;> simp [dist] <;> split <;> decide
  have realBound : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast small
  change (price f e : ℝ)/2 + (price f k : ℝ)/2 ≤ _ at pair
  rw [four] at pair
  have kpos : (0:ℝ) < price f k := by exact_mod_cast pos
  norm_num at pair
  linarith

theorem roots_equal {s t : Terminal n m} (eq : natural s = natural t) : s = t := by
  cases s <;> cases t <;> simp_all [natural]

/-- No positive route through a four-edge uses any other positive edge.
Its endpoints are the named terminal pair, in one of the two orientations. -/
theorem Witness.root_pair_routes {B : CenterCase n m centerOrigin} {f : Pinned B.G} {e : Fin B.G.nE}
    (W : Witness B f e) (j : Fin B.G.nE) (four : price f j = 4)
    {s t : Terminal n m} (l : f.val (B.G.edge j).1 = natural s) (r : f.val (B.G.edge j).2 = natural t)
    {z : Route B.G × ℝ} (mem : z ∈ W.stock) (pos : 0 < z.2) (used : z.1.uses j = true) :
    ((z.1.src = s ∧ z.1.dst = t) ∨ (z.1.src = t ∧ z.1.dst = s)) ∧
      ∀ k, k ≠ j → 0 < price f k → z.1.uses k = false := by
  have labels := W.forced j four z mem pos used
  rw [l,r] at labels
  constructor
  · rcases labels with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨roots_equal a,roots_equal b⟩
    · exact Or.inr ⟨roots_equal a,roots_equal b⟩
  · intro k ne pr
    exact excludes_other_positive f z.1 ne.symm used four pr (W.geodesic z mem pos)

/-- Labels and forbidden owner arms at both ends of the remote,
fully occupied four-edge. The same witness also describes every route
using the half-loaded four-edge; swapping the edge arguments gives the
complementary full and half loads. -/
theorem remote_pair (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (e j : Fin B.G.nE) (ne : j ≠ e) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (e4 : price f e = 4) (j4 : price f j = 4) :
    ∃ (W : Witness B f e) (s t : Terminal n m), dist s t = 2 ∧
      f.val (B.G.edge j).1 = natural s ∧ f.val (B.G.edge j).2 = natural t ∧ load W.stock j = 1 ∧
      (¬ ∃ k, B.G.Joins k (B.G.edge j).1 (B.G.terminal s)) ∧
      (¬ ∃ k, B.G.Joins k (B.G.edge j).2 (B.G.terminal t)) ∧
      ∀ z ∈ W.stock, 0 < z.2 → z.1.uses j = true →
        ((z.1.src = s ∧ z.1.dst = t) ∨ (z.1.src = t ∧ z.1.dst = s)) ∧
        ∀ k, k ≠ j → 0 < price f k → z.1.uses k = false := by
  obtain ⟨W⟩ := B.shave_price_four f slack e oe e4 (dual _)
  obtain ⟨s,t,l,r,pair⟩ := natural_pair j4
  have full := W.full j ne (by rw [j4]; decide)
  have heavy : 1/2 < load W.stock j := by rw [full]; norm_num
  have forward : B.G.Joins j (B.G.edge j).1 (B.G.edge j).2 := Or.inl (Prod.eta _).symm
  have backward : B.G.Joins j (B.G.edge j).2 (B.G.edge j).1 := Or.inr (Prod.eta _).symm
  have long : 3 ≤ siteDist (f.val (B.G.edge j).1) (f.val (B.G.edge j).2) := by change 3 ≤ price f j; omega
  have noS := B.no_own_arm_at_heavy_long dual oj.1 oj.2 j forward f s l long W.stock W.feasible W.saturated W.geodesic heavy
  have noT := B.no_own_arm_at_heavy_long dual oj.2 oj.1 j backward f t r (by rwa [siteDist_symm])
    W.stock W.feasible W.saturated W.geodesic heavy
  exact ⟨W,s,t,pair,l,r,full,noS,noT,fun z mem pos used => W.root_pair_routes j j4 l r mem pos used⟩

end
end Multiflow.DoubleClique.Island.PriceFour
