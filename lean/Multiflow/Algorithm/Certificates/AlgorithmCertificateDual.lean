import Multiflow.Model.Duality.GammaDuality
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

/-! A rational edge-length certificate for infeasibility of all six prescribed commodities. -/
namespace Multiflow.AlgorithmCertificate

structure Dual (G : Instance) where
  length : Fin G.nE → ℚ
  potential : Commodity → Fin G.nV → ℚ

def commodities : Finset Commodity := Commodity.all.toFinset

@[simp] theorem mem_commodities (k : Commodity) : k ∈ commodities := by
  rcases k with ⟨s,p⟩
  cases s <;> cases p <;> decide

def Dual.gap {G : Instance} (d : Dual G) (k : Commodity) : ℚ :=
  d.potential k (G.target k) - d.potential k (G.source k)

def Dual.cost {G : Instance} (d : Dual G) : ℚ := ∑ e, (G.capacity e : ℚ) * d.length e

def Dual.demandValue {G : Instance} (d : Dual G) : ℚ :=
  ∑ k ∈ commodities, (G.demand k : ℚ) * d.gap k

def Dual.edgeOK {G : Instance} (d : Dual G) (k : Commodity) (e : Fin G.nE) : Prop :=
  d.potential k (G.edge e).2 - d.potential k (G.edge e).1 ≤ d.length e ∧
  d.potential k (G.edge e).1 - d.potential k (G.edge e).2 ≤ d.length e

instance {G : Instance} (d : Dual G) (k : Commodity) (e : Fin G.nE) : Decidable (d.edgeOK k e) := by
  unfold Dual.edgeOK
  infer_instance

/-- Two comparisons per commodity per physical edge and one strict total comparison. -/
def checkDual (G : Instance) (d : Dual G) : Bool :=
  decide ((∀ e, 0 ≤ d.length e) ∧ (∀ k ∈ commodities, ∀ e, d.edgeOK k e) ∧ d.cost < d.demandValue)

theorem checkDual_iff {G : Instance} {d : Dual G} : checkDual G d = true ↔
    (∀ e, 0 ≤ d.length e) ∧ (∀ k e, d.edgeOK k e) ∧ d.cost < d.demandValue := by
  simp [checkDual]

private theorem walk_gap {G : Instance} (d : Dual G) (k : Commodity) (dom : ∀ e, d.edgeOK k e)
    (ss : List (Fin G.nE × Fin G.nV)) {u v} (hw : G.WalksTo u ss v) :
    d.potential k v - d.potential k u ≤ (ss.map fun z => d.length z.1).sum := by
  induction ss generalizing u with
  | nil => change u = v at hw; subst v; simp
  | cons a ss ih =>
    rcases a with ⟨e,w⟩
    obtain ⟨joins,walk⟩ := hw
    have one : d.potential k w - d.potential k u ≤ d.length e := by
      rcases joins with forward | back
      · simpa only [forward] using (dom e).1
      · simpa only [back] using (dom e).2
    have tail := ih walk
    simp only [List.map_cons,List.sum_cons]
    linarith

private theorem route_gap {G : Instance} (d : Dual G) (dom : ∀ k e, d.edgeOK k e) (p : Route G) :
    (d.gap p.commodity : ℝ) ≤ ∑ e, if p.uses e then (d.length e : ℝ) else 0 := by
  have h := walk_gap d p.commodity (dom _) p.steps p.walksTo
  let edges := p.steps.map Prod.fst
  have support : Finset.univ.filter (fun e => p.uses e = true) = edges.toFinset := by
    ext e
    simp [edges, Route.uses, List.contains_iff_mem]
  rw [← Finset.sum_filter, support, List.sum_toFinset _ (Gamma.edges_nodup _ p.walksTo p.simple)]
  change _ ≤ (edges.map fun e => (d.length e : ℝ)).sum
  have hr : (d.gap p.commodity : ℚ) ≤ (edges.map d.length).sum := by
    simpa [Dual.gap,edges,List.map_map,Function.comp_def] using h
  have casted : (d.gap p.commodity : ℝ) ≤ ((edges.map d.length).sum : ℚ) := by exact_mod_cast hr
  simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def] using casted

private theorem stock_gap {G : Instance} (d : Dual G) (dom : ∀ k e, d.edgeOK k e) (F : RealStock G)
    (nn : ∀ x ∈ F, 0 ≤ x.2) :
    (∑ k ∈ commodities, F.amount k * (d.gap k : ℝ)) ≤ ∑ e, F.load e * (d.length e : ℝ) := by
  induction F with
  | nil => simp [RealStock.amount,Stock.amount,RealStock.load,Stock.load,Stock.weightWhere]
  | cons entry F ih =>
    obtain ⟨p,w⟩ := entry
    have w0 : 0 ≤ w := nn _ List.mem_cons_self
    have tail := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    have a (k) : RealStock.amount ((p,w)::F) k =
        (if p.commodity = k then w else 0) + RealStock.amount F k := by simp [RealStock.amount,Stock.amount,Stock.weightWhere]
    have l (e) : RealStock.load ((p,w)::F) e = (if p.uses e then w else 0) + RealStock.load F e := by rfl
    simp only [a,l,add_mul,Finset.sum_add_distrib]
    apply add_le_add _ tail
    have lhs : (∑ k ∈ commodities, (if p.commodity = k then w else 0) * (d.gap k : ℝ)) =
        w * (d.gap p.commodity : ℝ) := by simp [ite_mul]
    rw [lhs]
    refine (mul_le_mul_of_nonneg_left (route_gap d dom p) w0).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : p.uses e <;> simp [h]

/-- A strict rational separator excludes the original real path stock, without an Euler assumption. -/
theorem checkDual_sound {G : Instance} {d : Dual G} (accepted : checkDual G d = true) :
    ¬ G.FractionallyFeasible := by
  obtain ⟨lengths,dom,strict⟩ := checkDual_iff.mp accepted
  rintro ⟨F,nn,quantities,capacities⟩
  have h := stock_gap d dom F nn
  simp only [quantities] at h
  have bound : (∑ e, F.load e * (d.length e : ℝ)) ≤ ∑ e, (G.capacity e : ℝ) * (d.length e : ℝ) := by
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (capacities e) (by exact_mod_cast lengths e)
  have sep : (∑ e, (G.capacity e : ℝ) * (d.length e : ℝ)) <
      ∑ k ∈ commodities, (G.demand k : ℝ) * (d.gap k : ℝ) := by
    unfold Dual.cost Dual.demandValue at strict
    have hcast : ((∑ e, (G.capacity e : ℚ) * d.length e : ℚ) : ℝ) <
        ((∑ k ∈ commodities, (G.demand k : ℚ) * d.gap k : ℚ) : ℝ) := by exact_mod_cast strict
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] using hcast
  exact (not_lt_of_ge (h.trans bound)) sep

end Multiflow.AlgorithmCertificate
