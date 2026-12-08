import Multiflow.Model.Duality.GammaUncrossing
import Multiflow.Existence.Splitting.Reductions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! # Weak Γ duality and equality on physical paths

A feasible stock forces the cost of every naturally pinned map to be at
least four times total demand. Equality forces geodesicity and saturation.
-/
namespace Multiflow.Gamma
open BigOperators

def naturalLabel (side : Bool) (i : Fin 3) : Label :=
  ⟨(if side then 4 else 1) + i.val, by cases side <;> simp <;> omega⟩

def NaturalPins (G : Instance) (f : Fin G.nV → Label) : Prop :=
  ∀ b i, f (G.terminal b i) = naturalLabel b i

private theorem endpoint_dist (k : Commodity) :
    dist (naturalLabel k.side k.pair.left) (naturalLabel k.side k.pair.right) = 4 := by
  rcases k with ⟨b,k⟩
  cases b <;> cases k <;> decide

noncomputable def edgePrice {G : Instance} (f : Fin G.nV → Label) (e : Fin G.nE) : ℝ :=
  dist (f (G.edge e).1) (f (G.edge e).2)

noncomputable def routeLength {G : Instance} (f : Fin G.nV → Label) (p : Route G) : ℝ :=
  ∑ e, if p.uses e then edgePrice f e else 0

noncomputable def mapCost (G : Instance) (f : Fin G.nV → Label) : ℝ :=
  ∑ e, (G.capacity e : ℝ) * edgePrice f e

noncomputable def targetCost (G : Instance) : ℝ :=
  4 * (Commodity.all.map fun k => (G.demand k : ℝ)).sum

theorem edges_nodup {G : Instance} (steps : List (Fin G.nE × Fin G.nV))
    {u v : Fin G.nV} (hw : G.WalksTo u steps v) (hs : (u :: steps.map Prod.snd).Nodup) :
    (steps.map Prod.fst).Nodup := by
  induction steps generalizing u with
  | nil => simp
  | cons step rest ih =>
    rcases step with ⟨e,w⟩
    obtain ⟨joins, tail⟩ := hw
    obtain ⟨fresh, simpleTail⟩ := List.nodup_cons.mp hs
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail simpleTail⟩
    intro used
    obtain ⟨hu,hv⟩ := Reductions.endpoints_visited rest tail used
    rcases joins with he | he
    · exact fresh (by simpa [he] using hu)
    · exact fresh (by simpa [he] using hv)

theorem walk_bound {G : Instance} (f : Fin G.nV → Label)
    (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV} (hw : G.WalksTo u steps v) :
    (dist (f u) (f v) : ℝ) ≤ (steps.map (fun h => edgePrice f h.1)).sum := by
  induction steps generalizing u with
  | nil =>
    change u = v at hw
    subst v
    simp [(dist_eq_zero (f u) (f u)).mpr rfl]
  | cons step rest ih =>
    rcases step with ⟨e,w⟩
    obtain ⟨joins, tail⟩ := hw
    have head : edgePrice f e = dist (f u) (f w) := by
      rcases joins with he | he
      · simp [edgePrice, he]
      · simp only [edgePrice, he]
        rw [dist_symm]
    have tri : (dist (f u) (f v) : ℝ) ≤ (dist (f u) (f w) : ℝ) + (dist (f w) (f v) : ℝ) :=
      by exact_mod_cast dist_triangle (f u) (f w) (f v)
    simpa [head] using tri.trans (add_le_add_left (ih tail) (dist (f u) (f w) : ℝ))

theorem routeLength_eq_steps {G : Instance} (f : Fin G.nV → Label) (p : Route G) :
    routeLength f p = (p.steps.map (fun h => edgePrice f h.1)).sum := by
  let edges := p.steps.map Prod.fst
  have support : Finset.univ.filter (fun e => p.uses e = true) = edges.toFinset := by
    ext e
    simp [edges, Route.uses, List.contains_iff_mem]
  unfold routeLength
  rw [← Finset.sum_filter, support, List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simp [edges, List.map_map, Function.comp_def]

theorem routeLength_ge_four {G : Instance} {f : Fin G.nV → Label} (pin : NaturalPins G f)
    (p : Route G) : 4 ≤ routeLength f p := by
  have walk := walk_bound f p.steps p.walksTo
  rw [routeLength_eq_steps]
  have ep : dist (f (G.source p.commodity)) (f (G.target p.commodity)) = 4 := by
    change dist (f (G.terminal _ _)) (f (G.terminal _ _)) = 4
    rw [pin, pin]
    exact endpoint_dist p.commodity
  rw [ep] at walk
  simpa using walk

theorem quota_sum (G : Instance) (F : RealStock G) :
    (Commodity.all.map (fun k => F.amount k)).sum = (F.map Prod.snd).sum := by
  induction F with
  | nil => simp [Commodity.all, RealStock.amount, Stock.amount, Stock.weightWhere]
  | cons entry rest ih =>
    rcases entry with ⟨p,w⟩
    have head (k : Commodity) : RealStock.amount ((p,w) :: rest) k =
        (if p.commodity = k then w else 0) + RealStock.amount rest k := by
      simp [RealStock.amount, Stock.amount, Stock.weightWhere]
    simp only [List.map_cons, List.sum_cons, head, List.sum_map_add]
    rw [ih]
    congr 1
    rcases h : p.commodity with ⟨b,k⟩
    cases b <;> cases k <;> simp [Commodity.all]

theorem used_cost (G : Instance) (f : Fin G.nV → Label) (F : RealStock G) :
    ∑ e, F.load e * edgePrice f e = (F.map (fun x => x.2 * routeLength f x.1)).sum := by
  induction F with
  | nil => simp [RealStock.load, Stock.load, Stock.weightWhere]
  | cons entry rest ih =>
    rcases entry with ⟨p,w⟩
    have head (e : Fin G.nE) : RealStock.load ((p,w) :: rest) e =
        (if p.uses e then w else 0) + RealStock.load rest e := by rfl
    simp only [head, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    rw [routeLength, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp

private theorem nonneg_list_sum {α : Type*} (l : List α) (g : α → ℝ)
    (hg : ∀ x ∈ l, 0 ≤ g x) : 0 ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    exact add_nonneg (hg x (by simp)) (ih fun y hy => hg y (by simp [hy]))

private theorem le_list_sum {α : Type*} (l : List α) (g : α → ℝ)
    (hg : ∀ x ∈ l, 0 ≤ g x) {x : α} (hx : x ∈ l) : g x ≤ (l.map g).sum := by
  induction l with
  | nil => simp at hx
  | cons y rest ih =>
    have ht : ∀ z ∈ rest, 0 ≤ g z := fun z hz => hg z (by simp [hz])
    rcases List.mem_cons.mp hx with rfl | hy
    · exact le_add_of_nonneg_right (nonneg_list_sum rest g ht)
    · exact (ih ht hy).trans (le_add_of_nonneg_left (hg y (by simp)))

/-- The exact slack is the sum of unused priced capacity and path detours. -/
theorem slack_identity {G : Instance} (f : Fin G.nV → Label) (F : RealStock G)
    (quota : ∀ k, F.amount k = (G.demand k : ℝ)) :
    mapCost G f - targetCost G =
      (∑ e, ((G.capacity e : ℝ) - F.load e) * edgePrice f e) +
      (F.map (fun x => x.2 * (routeLength f x.1 - 4))).sum := by
  have hq := quota_sum G F
  simp only [quota] at hq
  simp only [mapCost, targetCost, sub_mul, Finset.sum_sub_distrib, used_cost, hq]
  have part : (F.map (fun x => x.2 * (routeLength f x.1 - 4))).sum =
      (F.map (fun x => x.2 * routeLength f x.1)).sum - (F.map Prod.snd).sum * 4 := by
    clear hq quota
    induction F with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [part]
  ring

/-- Weak duality for the original six prescribed commodities. -/
theorem weak_duality {G : Instance} (hG : G.FractionallyFeasible) (f : Fin G.nV → Label)
    (pin : NaturalPins G f) : targetCost G ≤ mapCost G f := by
  obtain ⟨F, hn, hq, hc⟩ := hG
  have he : ∀ e, 0 ≤ ((G.capacity e : ℝ) - F.load e) * edgePrice f e :=
    fun e => mul_nonneg (sub_nonneg.mpr (hc e)) (Nat.cast_nonneg _)
  have hp : ∀ x ∈ F, 0 ≤ x.2 * (routeLength f x.1 - 4) :=
    fun x hx => mul_nonneg (hn x hx) (sub_nonneg.mpr (routeLength_ge_four pin x.1))
  exact sub_nonneg.mp ((slack_identity f F hq).symm ▸
    add_nonneg (Finset.sum_nonneg (fun e _ => he e)) (nonneg_list_sum F _ hp))

/-- Any feasible stock and a tight potential satisfy complementary
slackness on every positive-weight path and every positively priced edge. -/
theorem tight_stock {G : Instance} (f : Fin G.nV → Label) (pin : NaturalPins G f)
    (F : RealStock G) (hn : ∀ x ∈ F, 0 ≤ x.2) (hq : ∀ k, F.amount k = (G.demand k : ℝ))
    (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ)) (tight : mapCost G f = targetCost G) :
    (∀ e, 0 < edgePrice f e → F.load e = (G.capacity e : ℝ)) ∧
    (∀ x ∈ F, 0 < x.2 → routeLength f x.1 = 4) := by
  have he : ∀ e, 0 ≤ ((G.capacity e : ℝ) - F.load e) * edgePrice f e :=
    fun e => mul_nonneg (sub_nonneg.mpr (hc e)) (Nat.cast_nonneg _)
  have hp : ∀ x ∈ F, 0 ≤ x.2 * (routeLength f x.1 - 4) :=
    fun x hx => mul_nonneg (hn x hx) (sub_nonneg.mpr (routeLength_ge_four pin x.1))
  have hse := Finset.sum_nonneg (s := Finset.univ) (fun e _ => he e)
  have hsp := nonneg_list_sum F _ hp
  have hi := slack_identity f F hq
  rw [tight, sub_self] at hi
  constructor
  · intro e pos
    have h := Finset.single_le_sum (fun e _ => he e) (Finset.mem_univ e)
    have zero : ((G.capacity e : ℝ) - F.load e) * edgePrice f e = 0 := by
      linarith only [h, hsp, hi, he e]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (ne_of_gt pos))).symm
  · intro x hx pos
    have h := le_list_sum F _ hp hx
    have zero : x.2 * (routeLength f x.1 - 4) = 0 := by linarith only [h, hse, hi, hp x hx]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (ne_of_gt pos))

end Multiflow.Gamma
