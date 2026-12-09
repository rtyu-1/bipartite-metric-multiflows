import Multiflow.Results.Unweighted.DoubleCliqueHiraiStarPoint
import Multiflow.Results.Unweighted.DoubleCliqueHiraiLinearDuality
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedColourBudgets
import Multiflow.Optimization.Pricing.DoubleCliqueContinuousStar
import Multiflow.Model.TerminalMetrics.DoubleCliqueTerminalDistances

/-! Projection of the physical, unweighted path-packing dual to the product
of two unit stars. Distances and star radii here are in twice the physical
price units. Opposite-colour terminal balls may overlap. -/
namespace Multiflow.DoubleClique.HiraiStar
open SameColourPacking (Clique)
open private SameColourPacking.Clique.idx SameColourPacking.Clique.idx_inj
  SameColourPacking.Clique.walk SameColourPacking.one_colour_distance
  from Multiflow.Results.Unweighted.DoubleCliqueUnweightedColourBudgets
open private Threshold.nearest Threshold.height Threshold.star_edge
  from Multiflow.Optimization.Pricing.DoubleCliqueContinuousStar

variable {n m r : ℕ} {G : Network n m} {l : Fin G.nE → ℝ}

private theorem clique_prices (A : Clique G r) (h : HiraiPaths.PriceFeasible HiraiPaths.commodity G l) :
    Admissible A.network (fun e => 2 * l e) := by
  refine ⟨fun e => mul_nonneg (by norm_num) (h.1 e),fun p => ?_⟩
  let i := SameColourPacking.Clique.idx p.src
  let j := SameColourPacking.Clique.idx p.dst
  have ne : i ≠ j := fun eq => p.distinct (SameColourPacking.Clique.idx_inj eq)
  let q : HiraiPaths.Path G := ⟨A.tag i,A.tag j,fun eq => ne (A.tag.injective eq),
    p.steps,(SameColourPacking.Clique.walk A _ _ _).1 p.walksTo,p.simple⟩
  have lower := h.2 q
  change (HiraiPaths.commodity (A.tag i) (A.tag j) : ℝ) ≤ _ at lower
  simp only [HiraiPaths.commodity,A.same i j ne,if_true,Nat.cast_one] at lower
  have cost : pathLength (G := A.network) (fun e => 2*l e) p = 2*HiraiPaths.physicalLength l q := by
    unfold pathLength HiraiPaths.physicalLength
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change (if p.uses e then 2*l e else 0) = 2*(if p.uses e then l e else 0)
    split <;> simp
  rw [SameColourPacking.one_colour_distance _ _ p.distinct,cost]
  norm_num
  linarith

/-- A radial embedding for one bank. The initial open balls have radius
one in doubled units, and any vertex inside one of them has its unique arm. -/
structure Bank (A : Clique G r) (l : Fin G.nE → ℝ) where
  distance : Fin r → Fin G.nV → ℝ
  distance_nonneg : ∀ i v, 0 ≤ distance i v
  distance_self : ∀ i, distance i (G.terminal (A.tag i)) = 0
  distance_lip : ∀ i e, |distance i (G.edge e).1 - distance i (G.edge e).2| ≤ 2*l e
  disjoint : ∀ i j v, distance i v < 1 → distance j v < 1 → i = j
  arm : Fin G.nV → Fin r
  nearest : ∀ v i, distance (arm v) v ≤ distance i v
  radius : Fin G.nV → ℝ
  radial : ∀ v, radius v = max 0 (1 - distance (arm v) v)
  nonnegative : ∀ v, 0 ≤ radius v
  bounded : ∀ v, radius v ≤ 1
  at_terminal : ∀ i, arm (G.terminal (A.tag i)) = i ∧ radius (G.terminal (A.tag i)) = 1
  edge : ∀ e, Threshold.branchDist (arm (G.edge e).1) (arm (G.edge e).2)
    (radius (G.edge e).1) (radius (G.edge e).2) ≤ 2*l e

/-- Same-colour price separation on original paths implies disjoint balls
and the star-tree edge inequality, including distinct arms of the tree. -/
theorem bank_projection (A : Clique G r) (hr : 0 < r)
    (h : HiraiPaths.PriceFeasible HiraiPaths.commodity G l) : Nonempty (Bank A l) := by
  obtain ⟨d,nn,_,at_root,_,lip,separate,across⟩ := exists_terminal_distances (clique_prices A h)
  let d' (i : Fin r) (v : Fin G.nV) := d (.inl i) v
  choose arm least using fun v : Fin G.nV => Threshold.nearest hr (fun i => d' i v)
  let radius (v : Fin G.nV) := Threshold.height (d' (arm v) v)
  have self (i : Fin r) : d' i (G.terminal (A.tag i))=0 := at_root (.inl i)
  have disjoint (i j : Fin r) (v : Fin G.nV) (hi : d' i v < 1) (hj : d' j v < 1) : i = j := by
    by_contra ne
    have sep := separate (.inl i) (.inl j) v
    change ((if i=j then 0 else 2 : ℕ) : ℝ) ≤ d' i v+d' j v at sep
    simp only [if_neg ne,Nat.cast_ofNat] at sep
    linarith
  refine ⟨⟨d',fun i => nn (.inl i),self,fun i => lip (.inl i),disjoint,arm,least,
    radius,fun _ => rfl,fun _ => le_max_left ..,?_,?_,?_⟩⟩
  · intro v
    apply max_le (by norm_num)
    have nonneg : 0 ≤ d' (arm v) v := nn _ _
    linarith
  · intro i
    let v := G.terminal (A.tag i)
    have chosen : d' (arm v) v = 0 :=
      le_antisymm ((least v i).trans_eq (self i)) (nn _ _)
    refine ⟨disjoint _ _ _ (chosen.trans_lt zero_lt_one) ((self i).trans_lt zero_lt_one),?_⟩
    change max 0 (1 - d' (arm v) v) = 1
    simp [chosen]
  · intro e
    apply Threshold.star_edge _ _ _ _ _ (mul_nonneg (by norm_num) (h.1 e))
      (least _) (least _) (fun a => lip (.inl a) e)
    intro ne
    change arm (G.edge e).1 ≠ arm (G.edge e).2 at ne
    have sep := across (.inl (arm (G.edge e).1)) (.inl (arm (G.edge e).2)) e
    simpa only [dist,if_neg ne,Nat.cast_ofNat] using sep

/-- Pinned on its own star, each supply terminal may have an independent
coordinate on the other star. -/
def Pinned (G : Network n m) (p : Fin G.nV → Point n m) : Prop :=
  (∀ a, (p (G.terminal (.inl a))).i = a ∧ (p (G.terminal (.inl a))).x = 1) ∧
  (∀ b, (p (G.terminal (.inr b))).j = b ∧ (p (G.terminal (.inr b))).y = 1)

theorem price_projection (hn : 0 < n) (hm : 0 < m)
    (h : HiraiPaths.PriceFeasible HiraiPaths.commodity G l) :
    ∃ p : Fin G.nV → Point n m, Pinned G p ∧
      ∀ e, (p (G.edge e).1).gap (p (G.edge e).2) ≤ 2*l e := by
  obtain ⟨r⟩ := bank_projection (Clique.red G) hn h
  obtain ⟨b⟩ := bank_projection (Clique.blue G) hm h
  exact ⟨fun v => ⟨r.arm v,b.arm v,r.radius v,b.radius v,r.nonnegative v,b.nonnegative v,
    r.bounded v,b.bounded v⟩, ⟨r.at_terminal,b.at_terminal⟩,fun e => max_le (r.edge e) (b.edge e)⟩

/-- The coordinates accompany a real maximum packing and its matching
optimal physical edge prices on the original graph. -/
theorem optimal_projection (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ) :
    ∃ (F : SameColourPacking.Packing G) (l : Fin G.nE → ℝ) (p : Fin G.nV → Point n m),
      SameColourPacking.Valid c F ∧ HiraiPaths.PriceFeasible HiraiPaths.commodity G l ∧
      SameColourPacking.mass F = (∑ e, l e * (c e : ℝ)) ∧
      (∀ H : SameColourPacking.Packing G, SameColourPacking.Valid c H →
        SameColourPacking.mass H ≤ SameColourPacking.mass F) ∧ Pinned G p ∧
      ∀ e, (p (G.edge e).1).gap (p (G.edge e).2) ≤ 2*l e := by
  obtain ⟨F,l,valid,feas,eq,best⟩ := HiraiPaths.unweighted_real_optimum G c
  obtain ⟨p,pins,edges⟩ := price_projection hn hm feas
  exact ⟨F,l,p,valid,feas,eq,best,pins,edges⟩

end Multiflow.DoubleClique.HiraiStar
