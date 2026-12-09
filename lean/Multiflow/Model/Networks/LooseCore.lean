import Multiflow.Model.Duality.CentralPotential
import Multiflow.Model.Networks.Slack
import Mathlib.Logic.Relation

/-! # The central label on a connected loose core

This form allows an arbitrary supply multigraph. A component connected
by strictly slack edges has a single label in any tight map. If each of
the six commodities has a positive path visiting that component, that
label is forced to be the center of Γ.
-/
namespace Multiflow.Gamma

private theorem walk_via {G : Instance} (f : Fin G.nV → Label)
    (steps : List (Fin G.nE × Fin G.nV)) {a b z : Fin G.nV} (hw : G.WalksTo a steps b)
    (hz : z ∈ a :: steps.map Prod.snd) :
    (dist (f a) (f z) : ℝ) + (dist (f z) (f b) : ℝ) ≤
      (steps.map (fun e => edgePrice f e.1)).sum := by
  induction steps generalizing a with
  | nil =>
    change a = b at hw
    obtain rfl : z = a := by simpa using hz
    subst b
    simp [(dist_eq_zero (f z) (f z)).mpr rfl]
  | cons step rest ih =>
    rcases step with ⟨e,w⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · simpa [(dist_eq_zero (f z) (f z)).mpr rfl] using walk_bound f ((e,w) :: rest) hw
    obtain ⟨joins, ht⟩ := hw
    have hb := ih ht hz
    have edge : edgePrice f e = dist (f a) (f w) := by
      rcases joins with h | h
      · simp [edgePrice, h]
      · simp only [edgePrice, h]
        rw [dist_symm]
    have tri : (dist (f a) (f z) : ℝ) ≤ (dist (f a) (f w) : ℝ) + (dist (f w) (f z) : ℝ) := by
      exact_mod_cast dist_triangle (f a) (f w) (f z)
    simp only [List.map_cons, List.sum_cons, edge]
    linarith only [tri, hb]

/-- A tight positive-weight path visits labels in the closed metric
interval between its two natural endpoints. -/
theorem visit_on_interval {G : Instance} {f : Fin G.nV → Label} (pin : NaturalPins G f)
    (p : Route G) {z : Fin G.nV} (hz : z ∈ G.source p.commodity :: p.steps.map Prod.snd)
    (exactLength : routeLength f p = 4) :
    dist (naturalLabel p.commodity.side p.commodity.pair.left) (f z) +
      dist (f z) (naturalLabel p.commodity.side p.commodity.pair.right) = 4 := by
  have h := walk_via f p.steps p.walksTo hz
  rw [← routeLength_eq_steps, exactLength] at h
  change (dist (f (G.terminal _ _)) (f z) : ℝ) + (dist (f z) (f (G.terminal _ _)) : ℝ) ≤ 4 at h
  rw [pin, pin] at h
  have hn : dist (naturalLabel p.commodity.side p.commodity.pair.left) (f z) +
      dist (f z) (naturalLabel p.commodity.side p.commodity.pair.right) ≤ 4 := by
    exact_mod_cast h
  have hd : ∀ k : Commodity,
      dist (naturalLabel k.side k.pair.left) (naturalLabel k.side k.pair.right) = 4 := by
    rintro ⟨b,k⟩
    cases b <;> cases k <;> decide
  exact hn.antisymm ((hd p.commodity) ▸ dist_triangle _ (f z) _)

/-- Adjacency witnessed by a physical edge with unused capacity. -/
def SlackAdjacent {G : Instance} (F : RealStock G) (a b : Fin G.nV) : Prop :=
  ∃ e, G.Joins e a b ∧ F.load e < (G.capacity e : ℝ)

private theorem constant_on_component {G : Instance} {f : Fin G.nV → Label} {F : RealStock G}
    (saturated : ∀ e, 0 < edgePrice f e → F.load e = (G.capacity e : ℝ)) {a b : Fin G.nV}
    (hb : Relation.ReflTransGen (SlackAdjacent F) a b) : f a = f b := by
  induction hb with
  | refl => rfl
  | tail _ last ih =>
    obtain ⟨e, hw, slack⟩ := last
    have hn : ¬ 0 < edgePrice f e := fun pos => slack.ne (saturated e pos)
    have zero : edgePrice f e = 0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
    unfold edgePrice at zero
    have dz : dist (f (G.edge e).1) (f (G.edge e).2) = 0 := by exact_mod_cast zero
    have eq := (dist_eq_zero _ _).mp dz
    rcases hw with he | he
    · exact ih.trans (by simpa [he] using eq)
    · exact ih.trans (by simpa [he] using eq.symm)

theorem six_intervals (x : Label)
    (h : ∀ k : Commodity, dist (naturalLabel k.side k.pair.left) x +
      dist x (naturalLabel k.side k.pair.right) = 4) : x = 0 := by
  let test (v : Label) := Commodity.all.all fun k =>
    decide (dist (naturalLabel k.side k.pair.left) v +
      dist v (naturalLabel k.side k.pair.right) = 4)
  have table : ∀ v : Label, test v = true → v = 0 := by decide +kernel
  exact table x (List.all_eq_true.mpr fun k _ => decide_eq_true (h k))

/-- One positive path of each commodity meets the same slack component.
Then every tight potential has the center label at every site of that
component, irrespective of the shapes of the routes outside it. -/
theorem center_on_loose_component {G : Instance} (F : RealStock G)
    (hn : ∀ x ∈ F, 0 ≤ x.2) (hq : ∀ k, F.amount k = (G.demand k : ℝ))
    (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ)) (a : Fin G.nV)
    (through : ∀ k : Commodity, ∃ entry ∈ F, entry.1.commodity = k ∧ 0 < entry.2 ∧
      ∃ z ∈ G.source entry.1.commodity :: entry.1.steps.map Prod.snd,
        Relation.ReflTransGen (SlackAdjacent F) a z)
    (f : Fin G.nV → Label) (pin : NaturalPins G f) (tight : mapCost G f = targetCost G) :
    ∀ b, Relation.ReflTransGen (SlackAdjacent F) a b → f b = 0 := by
  obtain ⟨sat,geo⟩ := tight_stock f pin F hn hq hc tight
  have ha : f a = 0 := by
    apply six_intervals
    intro k
    obtain ⟨entry, hmem, rfl, pos, z, visited, hz⟩ := through k
    have eq := visit_on_interval pin entry.1 visited (geo entry hmem pos)
    simpa only [← constant_on_component sat hz] using eq
  intro b hb
  exact (constant_on_component sat hb).symm.trans ha

theorem positive_entry {G : Instance} (F : RealStock G) (k : Commodity)
    (h : 0 < F.amount k) : ∃ entry ∈ F, entry.1.commodity = k ∧ 0 < entry.2 := by
  induction F with
  | nil => simp [RealStock.amount, Stock.amount, Stock.weightWhere] at h
  | cons pw tail ih =>
    rcases pw with ⟨p,w⟩
    have hh : RealStock.amount ((p,w) :: tail) k =
        (if p.commodity = k then w else 0) + RealStock.amount tail k := by
      simp [RealStock.amount, Stock.amount, Stock.weightWhere]
    rw [hh] at h
    by_cases ht : 0 < RealStock.amount tail k
    · obtain ⟨entry,hmem,good⟩ := ih ht
      exact ⟨entry,List.mem_cons_of_mem _ hmem,good⟩
    · by_cases hp : p.commodity = k
      · simp only [hp, if_true] at h
        exact ⟨(p,w), by simp, hp, by dsimp; linarith⟩
      · simp [hp, ht] at h

open Stems

/-- On the graph with private terminal stems, positivity of all six quotas
and individual slack witnesses on the connected old supply graph force the
central map to be the unique tight pinned map. Different edges may start
with different witnesses. -/
theorem unique_central_of_loose {G : Instance}
    (conn : ∀ a b : Fin G.nV, Relation.ReflTransGen
      (fun u v => ∃ e, G.Joins e u v) a b)
    (positive : ∀ k, 0 < G.demand k) (feasible : G.FractionallyFeasible)
    (loose : ∀ e : Fin G.nE, ∃ F : RealStock (attach G),
      F.Valid ∧ F.load (old e) < (G.capacity e : ℝ))
    (f : Fin (attach G).nV → Label) (pin : NaturalPins (attach G) f)
    (tight : mapCost (attach G) f = targetCost (attach G)) : f = central G := by
  let edges : List (Fin (attach G).nE) := (List.finRange G.nE).map old
  have localSlack (e) (h : e ∈ edges) : ∃ F : RealStock (attach G),
      F.Valid ∧ F.load e < ((attach G).capacity e : ℝ) := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    simpa only [cap_old] using loose e
  obtain ⟨F, valid, allSlack⟩ :=
    simultaneous_slack _ edges (extend_fractional feasible) localSlack
  let root := G.terminal false 0
  have connected (v : Fin G.nV) : Relation.ReflTransGen (SlackAdjacent F) (old root) (old v) := by
    induction conn root v with
    | refl => exact .refl
    | @tail u v _ he ih =>
      obtain ⟨e,joins⟩ := he
      apply ih.tail
      refine ⟨old e, ?_, allSlack _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)⟩
      rcases joins with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
  have through (k : Commodity) : ∃ entry ∈ F, entry.1.commodity = k ∧ 0 < entry.2 ∧
      ∃ z ∈ (attach G).source entry.1.commodity :: entry.1.steps.map Prod.snd,
        Relation.ReflTransGen (SlackAdjacent F) (old root) z := by
    have mass : 0 < F.amount k := by
      rw [valid.2.1]
      exact_mod_cast positive k
    obtain ⟨entry,hm,hk,pos⟩ := positive_entry F k mass
    let p := project entry.1
    have visited : old (G.source p.commodity) ∈ (extend p).steps.map Prod.snd := by
      simp [extend]
    change old (G.source p.commodity) ∈ (extend (project entry.1)).steps.map Prod.snd at visited
    rw [extend_project] at visited
    exact ⟨entry, hm, hk, pos, _, List.mem_cons_of_mem _ visited, connected _⟩
  have labels := center_on_loose_component F valid.1 valid.2.1 valid.2.2
    (old root) through f pin tight
  funext v
  refine Fin.addCases (motive := fun x => f x = central G x) ?_ ?_ v
  · intro x
    exact (labels _ (connected x)).trans (central_old G x).symm
  · intro a
    obtain ⟨b,i,rfl⟩ := tag_surj a
    exact (pin b i).trans (central_pinned G b i).symm

end Multiflow.Gamma
