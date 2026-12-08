import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

/-! At a fixed price-four physical edge, even the order of its two
natural labels is determined across all original slack-two potentials. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m}

private theorem fixed_ends (f : Pinned G) (p : Route G) {e : Fin G.nE}
    {u v : Fin G.nV} {xs ys : PhysicalSteps G}
    (shape : p.steps = xs ++ (e,v)::ys) (l : G.WalksTo (G.terminal p.src) xs u)
    (r : G.WalksTo v ys (G.terminal p.dst)) (h : price f e = 4)
    (geo : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
    f.val u = natural p.src ∧ f.val v = natural p.dst := by
  have bound : dist p.src p.dst ≤ 2 := by
    cases p.src <;> cases p.dst <;> simp [dist] <;> split <;> decide
  have bound' : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast bound
  rw [pathLength_eq_steps] at geo
  have cost : (siteCost f.val p.steps : ℝ) ≤ 4 := by linarith only [twice_prices f.val p.steps,geo,bound']
  have le : siteCost f.val p.steps ≤ 4 := by exact_mod_cast cost
  have left := distance_le_siteCost f.val xs l
  have right := distance_le_siteCost f.val ys r
  rw [f.property] at left right
  rw [shape,siteCost_append] at le
  change _ + (price f e + siteCost f.val ys) ≤ 4 at le
  exact ⟨((siteDist_eq_zero _ _).mp (by omega)).symm,(siteDist_eq_zero _ _).mp (by omega)⟩

/-- The positive half-unit on the shaved edge supplies one oriented
physical path that is geodesic for both potentials simultaneously. -/
theorem ordered_labels (B : CenterCase n m centerOrigin) (dual : PinnedDuality B.G)
    (f g : Pinned B.G) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (hg : pinnedCost B.c g = terminalCeiling B.G B.c + 1)
    (pf : price f e = 4) (pg : price g e = 4) :
    f.val (B.G.edge e).1 = g.val (B.G.edge e).1 ∧
    f.val (B.G.edge e).2 = g.val (B.G.edge e).2 := by
  classical
  obtain ⟨W⟩ := B.shave_price_four f hf e ord pf dual
  let c' (j : Fin B.G.nE) : ℝ := (B.c j : ℝ) - if j=e then 1/2 else 0
  have caps (j) : load W.stock j ≤ c' j := by
    by_cases h : j=e
    · subst j; simp [c',W.half,B.one]; norm_num
    · simpa [c',h] using W.feasible.2 j
  have reduced : (∑ j, lengthOf g.val j * c' j) = pinnedCost B.c g - lengthOf g.val e / 2 := by
    unfold c' pinnedCost dualCost
    simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    ring
  have charge : lengthOf g.val e = 2 := by change (price g e : ℝ)/2 = 2; norm_num [pg]
  have tight : value W.stock = ∑ j, lengthOf g.val j * c' j := by
    rw [(ceiling_iff_saturated W.feasible).mpr W.saturated,reduced,hg,charge]; ring
  have adm := pinned_admissible g.val g.property
  have equal : value W.stock = weightedLength (lengthOf g.val) W.stock := by
    apply (value_le_weighted adm _ W.feasible.1).antisymm
    rw [interchange,tight]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (caps j) (adm.1 j))
  obtain ⟨p,a,mem,pos,used⟩ := positive_use W.stock e (by rw [W.half]; norm_num)
  obtain ⟨xs,ys,u,v,shape,left,link,right⟩ := factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have pfEnds := fixed_ends f p shape left right pf (W.geodesic _ mem pos)
  have pgEnds := fixed_ends g p shape left right pg (tight_of_weighted_eq adm _ W.feasible.1 equal _ mem pos)
  rcases link with h|h <;> simp [h,pfEnds.1,pfEnds.2,pgEnds.1,pgEnds.2]

end
end Multiflow.DoubleClique.Island.PriceFour
