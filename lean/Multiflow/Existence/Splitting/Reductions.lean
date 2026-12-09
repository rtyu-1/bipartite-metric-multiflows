import Multiflow.Model.Networks.Model

/-! An integral subcase on the original path model. If every route for a given
commodity in a feasible stock has the same edge incidences, one may pool the
stock by commodity without changing any edge load. -/

namespace Multiflow
namespace Reductions

variable {G : Instance}

/-- The test can inspect the route, provided it is constant within each
commodity that occurs in this stock. -/
private def StableOn (F : RealStock G) (test : Route G → Bool) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x.1.commodity = y.1.commodity → test x.1 = test y.1

private theorem weight_congr (F : RealStock G) {P Q : Route G → Bool}
    (h : ∀ x ∈ F, P x.1 = Q x.1) :
    Stock.weightWhere F P = Stock.weightWhere F Q := by
  induction F with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨p,w⟩
    rw [Stock.weightWhere, Stock.weightWhere,
      show P p = Q p from h (p,w) (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem weight_false (F : RealStock G) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨p,w⟩
    simp [Stock.weightWhere, ih]

private def groupTest (k : Commodity) (P : Route G → Bool) (p : Route G) : Bool :=
  decide (p.commodity = k) && P p

private def occurs (F : RealStock G) (k : Commodity) : Prop :=
  ∃ x : Route G × ℝ, x ∈ F ∧ x.1.commodity = k

/-- Use one of the original routes for each commodity with at least one entry. -/
private noncomputable def oneGroup (F : RealStock G) (k : Commodity) : NatStock G := by
  classical
  exact if h : occurs F k then [(h.choose.1, G.demand k)] else []

private theorem group_weight (F : RealStock G) (k : Commodity) (P : Route G → Bool)
    (hp : StableOn F P) (hq : F.amount k = (G.demand k : ℝ)) :
    ((Stock.weightWhere (oneGroup F k) P : Nat) : ℝ) =
      Stock.weightWhere F (groupTest k P) := by
  classical
  by_cases h : occurs F k
  · obtain ⟨hm, hk⟩ := h.choose_spec
    cases hv : P h.choose.1 with
    | false =>
      have heq : Stock.weightWhere F (groupTest k P) = 0 := by
        apply Eq.trans (weight_congr F (Q := fun _ => false) ?_) (weight_false F)
        intro x hx
        by_cases hxc : x.1.commodity = k
        · have hh := hp x hx _ hm (hxc.trans hk.symm)
          simp [groupTest, hxc, hh, hv]
        · simp [groupTest, hxc]
      simp [oneGroup, h, Stock.weightWhere, hv, heq]
    | true =>
      have heq : Stock.weightWhere F (groupTest k P) = F.amount k := by
        apply weight_congr
        intro x hx
        by_cases hxc : x.1.commodity = k
        · have hh := hp x hx _ hm (hxc.trans hk.symm)
          simp [groupTest, hxc, hh, hv]
        · simp [groupTest, hxc]
      simp [oneGroup, h, Stock.weightWhere, hv, heq, hq]
  · have heq : Stock.weightWhere F (groupTest k P) = 0 := by
      apply Eq.trans (weight_congr F (Q := fun _ => false) ?_) (weight_false F)
      intro x hx
      have hn : x.1.commodity ≠ k := fun he => h ⟨x,hx,he⟩
      simp [groupTest, hn]
    simp [oneGroup, h, Stock.weightWhere, heq]

private theorem six_groups (F : RealStock G) (P : Route G → Bool) :
    Stock.weightWhere F P =
      (Commodity.all.map fun k => Stock.weightWhere F (groupTest k P)).sum := by
  induction F with
  | nil => simp [Stock.weightWhere, Commodity.all]
  | cons t rest ih =>
    rcases t with ⟨p,w⟩
    cases hp : p.commodity with
    | mk s a =>
      cases s <;> cases a <;> cases hv : P p <;>
      simp [Stock.weightWhere, Commodity.all, groupTest, hp, hv] at ih ⊢ <;>
      rw [ih] <;> ac_rfl

private noncomputable def pooled (F : RealStock G) : NatStock G :=
  Commodity.all.flatMap (oneGroup F)

private theorem pooled_weight (F : RealStock G) (P : Route G → Bool)
    (hp : StableOn F P) (hq : ∀ k, F.amount k = (G.demand k : ℝ)) :
    ((Stock.weightWhere (pooled F) P : Nat) : ℝ) = Stock.weightWhere F P := by
  rw [six_groups F P]
  unfold pooled
  generalize Commodity.all = ks
  induction ks with
  | nil => simp [Stock.weightWhere]
  | cons k ks ih =>
    simp only [List.flatMap_cons, NatStock.weightWhere_append, Nat.cast_add,
      List.map_cons, List.sum_cons, group_weight F k P hp (hq k), ih]

/-- An integer solution already exists when each commodity in a feasible real
stock is supported on routes with identical edge usage. No parity is needed. -/
theorem integral_of_rigid_stock (F : RealStock G)
    (quota : ∀ k, F.amount k = (G.demand k : ℝ))
    (capacity : ∀ e, F.load e ≤ (G.capacity e : ℝ))
    (rigid : ∀ x ∈ F, ∀ y ∈ F, x.1.commodity = y.1.commodity →
      ∀ e, x.1.uses e = y.1.uses e) :
    ∃ N : NatStock G, (∀ k, N.amount k = G.demand k) ∧ ∀ e, N.load e ≤ G.capacity e := by
  refine ⟨pooled F, ?_, ?_⟩
  · intro k
    have h := pooled_weight F (fun p => decide (p.commodity = k))
      (fun x _ y _ hxy => by simp [hxy]) quota
    exact Nat.cast_inj (R := ℝ) |>.mp (h.trans (quota k))
  · intro e
    have h := pooled_weight F (fun p => p.uses e)
      (fun x hx y hy hxy => rigid x hx y hy hxy e) quota
    exact Nat.cast_le (α := ℝ) |>.mp (h.le.trans (capacity e))

private def doubleWeights (F : NatStock G) : NatStock G :=
  F.map fun ⟨p,w⟩ => (p,2*w)

private theorem double_weight (F : NatStock G) (P : Route G → Bool) :
    Stock.weightWhere (doubleWeights F) P = 2 * Stock.weightWhere F P := by
  induction F with
  | nil => simp [doubleWeights, Stock.weightWhere]
  | cons t rest ih =>
    rcases t with ⟨p,w⟩
    change (if P p then 2*w else 0) + Stock.weightWhere (doubleWeights rest) P =
      2 * ((if P p then w else 0) + Stock.weightWhere rest P)
    cases h : P p <;> simp [ih, Nat.mul_add]

/-- In particular, fractional feasibility implies half-integral feasibility
on any graph whose simple routes for each terminal pair agree edge by edge. -/
theorem halfIntegral_of_unique_edge_usage (G : Instance)
    (rigid : ∀ p q : Route G, p.commodity = q.commodity → ∀ e, p.uses e = q.uses e)
    (feasible : G.FractionallyFeasible) : G.HalfIntegrallyFeasible := by
  obtain ⟨F, _, hq, hc⟩ := feasible
  obtain ⟨N, nq, nc⟩ := integral_of_rigid_stock F hq hc (fun x _ y _ => rigid x.1 y.1)
  refine ⟨doubleWeights N, ?_, ?_⟩
  · intro k
    exact (double_weight N _).trans (congrArg (fun v => 2*v) (nq k))
  · intro e
    exact (double_weight N _).le.trans (Nat.mul_le_mul_left 2 (nc e))

/-- A finite undirected multigraph is a forest when each edge is a bridge:
a vertex cut crosses that edge and no other edge. This also excludes loops
and pairs of parallel edges, and allows isolated vertices. -/
def SupplyForest (G : Instance) : Prop :=
  ∀ e, ∃ shore : Fin G.nV → Bool, ∀ f, shore (G.edge f).1 ≠ shore (G.edge f).2 ↔ f = e

theorem endpoints_visited (steps : List (Fin G.nE × Fin G.nV))
    {u v : Fin G.nV} {e : Fin G.nE} (walk : G.WalksTo u steps v)
    (used : e ∈ steps.map Prod.fst) :
    (G.edge e).1 ∈ u :: steps.map Prod.snd ∧ (G.edge e).2 ∈ u :: steps.map Prod.snd := by
  induction steps generalizing u with
  | nil => simp at used
  | cons t rest ih =>
    rcases t with ⟨f,w⟩
    obtain ⟨hw, hr⟩ := walk
    rcases List.mem_cons.mp used with he | he
    · subst e
      rcases hw with h | h <;> simp [h]
    · obtain ⟨h₁,h₂⟩ := ih hr he
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

/-- A simple path uses the sole edge crossing a cut exactly when its endpoints
are on opposite sides. Simplicity is used to prevent crossing back. -/
private theorem bridge_mem_iff {e : Fin G.nE} (shore : Fin G.nV → Bool)
    (onlyEdge : ∀ f, shore (G.edge f).1 ≠ shore (G.edge f).2 ↔ f = e)
    (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV}
    (walk : G.WalksTo u steps v) (simple : (u :: steps.map Prod.snd).Nodup) :
    e ∈ steps.map Prod.fst ↔ shore u ≠ shore v := by
  induction steps generalizing u with
  | nil =>
    change u = v at walk
    simp [walk]
  | cons t rest ih =>
    rcases t with ⟨f,w⟩
    obtain ⟨joins, tail⟩ := walk
    obtain ⟨fresh, simpleTail⟩ := List.nodup_cons.mp simple
    have cutHead : shore u ≠ shore w ↔ f = e := by
      rcases joins with h | h
      · simpa [h] using onlyEdge f
      · simpa [h, ne_comm] using onlyEdge f
    have useTail := ih tail simpleTail
    change (e ∈ f :: rest.map Prod.fst) ↔ _
    by_cases hf : f = e
    · subst f
      have noRepeat : e ∉ rest.map Prod.fst := by
        intro used
        have ⟨h₁,h₂⟩ := endpoints_visited rest tail used
        rcases joins with he | he
        · exact fresh (by simpa [he] using h₁)
        · exact fresh (by simpa [he] using h₂)
      have endSide : shore w = shore v := not_ne_iff.mp (fun h => noRepeat (useTail.mpr h))
      simp [← endSide, cutHead.mpr rfl]
    · have sameSide : shore u = shore w := not_ne_iff.mp (fun h => hf (cutHead.mp h))
      simpa [Ne.symm hf, sameSide] using useTail

/-- The full implication on arbitrary supply forests, with all six quotas and
unrestricted real path weights in the hypothesis. -/
theorem halfIntegral_of_supplyForest (G : Instance) (forest : SupplyForest G)
    (feasible : G.FractionallyFeasible) : G.HalfIntegrallyFeasible := by
  apply halfIntegral_of_unique_edge_usage G _ feasible
  intro p q hp e
  obtain ⟨shore, onlyEdge⟩ := forest e
  have uses_iff (r : Route G) : r.uses e = true ↔
      shore (G.source r.commodity) ≠ shore (G.target r.commodity) :=
    List.contains_iff_mem.trans (bridge_mem_iff shore onlyEdge r.steps r.walksTo r.simple)
  exact Bool.eq_iff_iff.mpr (by rw [uses_iff p, uses_iff q, hp])

end Reductions
end Multiflow
