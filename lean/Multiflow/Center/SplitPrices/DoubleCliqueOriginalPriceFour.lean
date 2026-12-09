import Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird

/-! Shaving one ordinary edge of doubled price four makes the same
slack-one pin tight. Every other positively priced edge is full in
that stock and every used edge of price four fixes both actual roots. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open Finset
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private tight_of_weighted_eq weightedLength interchange value_le_weighted from Multiflow.Model.Duality.DoubleCliquePrice
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {G : Network n m}

namespace PriceFour

def price (f : Pinned G) (e : Fin G.nE) : ℕ :=
  siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)

theorem natural_pair {a b : Site n m} (h : siteDist a b = 4) :
    ∃ s t : Terminal n m, a = natural s ∧ b = natural t ∧ dist s t = 2 := by
  have natural_at (u w : Site n m) (high : siteDist u w = 4) : ∃ t, u = natural t := by
    cases u with
    | left i => exact ⟨.inl i,rfl⟩
    | right j => exact ⟨.inr j,rfl⟩
    | center => cases w <;> simp [siteDist] at high
    | midpoint i j => cases w <;> simp [siteDist,leftPrice,rightPrice] at high <;> split_ifs at high <;> contradiction
  obtain ⟨s,rfl⟩ := natural_at a b h
  obtain ⟨t,rfl⟩ := natural_at b (natural s) (by simpa only [siteDist_symm b] using h)
  refine ⟨s,t,rfl,rfl,?_⟩
  rw [natural_distance] at h
  omega

theorem labels_of_used_edge (f : Pinned G) (p : Route G) (e : Fin G.nE) (used : p.uses e = true)
    (four : price f e = 4) (geo : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
    (natural p.src = f.val (G.edge e).1 ∧ natural p.dst = f.val (G.edge e).2) ∨
    (natural p.src = f.val (G.edge e).2 ∧ natural p.dst = f.val (G.edge e).1) := by
  have bound : dist p.src p.dst ≤ 2 := by
    rcases p.src with a|a <;> rcases p.dst with b|b <;> simp [dist] <;> split <;> decide
  have realBound : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast bound
  rw [pathLength_eq_steps] at geo
  have cost : (siteCost f.val p.steps : ℝ) ≤ 4 := by linarith only [twice_prices f.val p.steps,geo,realBound]
  have little : siteCost f.val p.steps ≤ 4 := by exact_mod_cast cost
  obtain ⟨before,after,u,v,shape,left,edge,right⟩ := factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have head := distance_le_siteCost f.val before left
  have tail := distance_le_siteCost f.val after right
  rw [f.property] at head tail
  rw [shape,siteCost_append] at little
  change _ + (price f e + siteCost f.val after) ≤ 4 at little
  have a : natural p.src = f.val u := (siteDist_eq_zero _ _).mp (by omega)
  have b : natural p.dst = f.val v := ((siteDist_eq_zero _ _).mp (by omega)).symm
  rcases edge with h|h
  · left; simpa only [h] using And.intro a b
  · right; simpa only [h] using And.intro a b

structure Witness (B : CenterCase n m centerOrigin) (f : Pinned B.G) (shaved : Fin B.G.nE) where
  stock : Stock B.G
  feasible : Feasible B.G B.c stock
  saturated : SaturatedPairing B.G B.c stock
  half : load stock shaved = 1/2
  full : ∀ e, e ≠ shaved → 0 < price f e → load stock e = 1
  geodesic : ∀ z ∈ stock, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst
  forced : ∀ e, price f e = 4 → ∀ z ∈ stock, 0 < z.2 → z.1.uses e = true →
    (natural z.1.src = f.val (B.G.edge e).1 ∧ natural z.1.dst = f.val (B.G.edge e).2) ∨
    (natural z.1.src = f.val (B.G.edge e).2 ∧ natural z.1.dst = f.val (B.G.edge e).1)

end PriceFour

theorem CenterCase.shave_price_four (B : CenterCase n m centerOrigin) (f : Pinned B.G)
    (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (e : Fin B.G.nE) (ordinary : IsOrdinaryEdge B.G e) (four : PriceFour.price f e = 4)
    (dual : PinnedDuality B.G) : Nonempty (PriceFour.Witness B f e) := by
  let δ (j : Fin B.G.nE) : ℝ := if j=e then 1/2 else 0
  have nonneg (j) : 0 ≤ δ j := by unfold δ; split <;> norm_num
  have on (j) (pos : 0 < δ j) : IsOrdinaryEdge B.G j := by
    by_cases h : j=e
    · exact h ▸ ordinary
    · simp [δ,h] at pos
  obtain ⟨F,feas,sat,top,loads⟩ := B.saturated_after_shaving dual δ nonneg on (by simp [δ])
  let C (j : Fin B.G.nE) : ℝ := (B.c j : ℝ)-δ j
  have reduced : (∑ j, lengthOf f.val j * C j) = pinnedCost B.c f - lengthOf f.val e/2 := by
    unfold C δ pinnedCost dualCost
    simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    ring
  have charge : lengthOf f.val e = 2 := by
    change (PriceFour.price f e : ℝ)/2 = 2
    norm_num [four]
  have tight : value F = ∑ j, lengthOf f.val j * C j := by linarith only [reduced,charge,slack,top]
  have adm := pinned_admissible f.val f.property
  have equal : value F = weightedLength (lengthOf f.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,tight]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (loads j) (adm.1 j))
  have geo := tight_of_weighted_eq adm F feas.1 equal
  have pay (j) (positive : 0 < lengthOf f.val j) : load F j = C j := by
    apply eq_of_le_of_not_lt (loads j)
    intro less
    exact positive.ne' (zero_price_of_slack _ adm F feas.1 C loads tight less)
  have half := pay _ (by rw [charge]; norm_num)
  norm_num [C,δ,B.one] at half
  refine ⟨F,feas,sat,half,?_,geo,fun j h z hz hp hu => PriceFour.labels_of_used_edge f z.1 j hu h (geo z hz hp)⟩
  intro j ne positive
  have realPos : 0 < lengthOf f.val j := by
    change 0 < (PriceFour.price f j : ℝ)/2
    positivity
  simpa [C,δ,ne,B.one] using pay j realPos

/-- On an ordinary edge carrying more than one half in a stock tight for
a natural-root pin, the root at either end of a long edge cannot be its
own physical terminal arm. -/
theorem CenterCase.no_own_arm_at_heavy_long (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H)
    {u v : Fin B.G.nV} (ou : CutParity.Ordinary B.G u) (ov : CutParity.Ordinary B.G v)
    (e : Fin B.G.nE) (link : B.G.Joins e u v)
    (f : Pinned B.G) (s : Terminal n m) (root : f.val u = natural s)
    (long : 3 ≤ siteDist (f.val u) (f.val v))
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (heavy : 1/2 < load F e) : ¬ ∃ k, B.G.Joins k u (B.G.terminal s) := by
  rintro ⟨k,arm⟩
  have diff : k ≠ e := by
    rintro rfl
    exact ov s (neighbor_unique link arm)
  have loopless := B.loopScan (by decide) dual s u ou
  obtain ⟨D,hk,he⟩ := fourFork_starting_at B.normal ou loopless k e diff (by rw [B.one]; decide)
    (by rw [B.one]; decide) (incident arm) (incident link)
  have own := neighbor_unique (D.joined (0,false)) (hk ▸ arm)
  have remote := neighbor_unique (D.joined (0,true)) (he ▸ link)
  have low := CenterSplit.Rooted.long_port_half B D dual s own f root (by rwa [remote]) F feas sat geo
  rw [he] at low
  exact (not_lt_of_ge low) heavy

end
end Multiflow.DoubleClique.Island
