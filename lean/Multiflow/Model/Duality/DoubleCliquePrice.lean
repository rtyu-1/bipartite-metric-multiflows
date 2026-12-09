import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The physical path/edge dual inequality for the free metric problem.
An optimal dual length may be a sum of several metric potentials. Every
positive edge of that length is full and every used route is tight whenever
a stock attains the dual bound. -/

namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

noncomputable def pathLength (l : Fin G.nE → ℝ) (p : Route G) : ℝ :=
  ∑ e, if p.uses e then l e else 0

noncomputable def dualCost (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) : ℝ :=
  ∑ e, l e * c e

def Admissible (G : Network n m) (l : Fin G.nE → ℝ) : Prop :=
  (∀ e, 0 ≤ l e) ∧ ∀ p : Route G, (dist p.src p.dst : ℝ) ≤ pathLength l p

theorem endpoints_visited (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV}
    {e : Fin G.nE} (walk : G.WalksTo u steps v) (used : e ∈ steps.map Prod.fst) :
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

theorem edges_nodup (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV}
    (walk : G.WalksTo u steps v) (simple : (u :: steps.map Prod.snd).Nodup) :
    (steps.map Prod.fst).Nodup := by
  induction steps generalizing u with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨e,w⟩
    obtain ⟨joins,tail⟩ := walk
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp simple
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail nd⟩
    intro used
    obtain ⟨h₁,h₂⟩ := endpoints_visited rest tail used
    rcases joins with h | h
    · exact fresh (by simpa [h] using h₁)
    · exact fresh (by simpa [h] using h₂)

theorem pathLength_eq_steps (l : Fin G.nE → ℝ) (p : Route G) :
    pathLength l p = (p.steps.map fun z => l z.1).sum := by
  let es := p.steps.map Prod.fst
  have support : Finset.univ.filter (fun e => p.uses e = true) = es.toFinset := by
    ext e
    simp [es, Route.uses, List.contains_iff_mem]
  unfold pathLength
  rw [← Finset.sum_filter, support, List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simp [es, List.map_map, Function.comp_def]

/-- A vertex potential that is Lipschitz on both orientations of every
physical edge bounds the potential increase along any walk. -/
theorem potential_bound (l : Fin G.nE → ℝ) (f : Fin G.nV → ℝ)
    (edgeBound : ∀ e u v, G.Joins e u v → f v - f u ≤ l e)
    (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV} (walk : G.WalksTo u steps v) :
    f v - f u ≤ (steps.map fun z => l z.1).sum := by
  induction steps generalizing u with
  | nil =>
    change u = v at walk
    subst v
    simp
  | cons t rest ih =>
    rcases t with ⟨e,w⟩
    obtain ⟨joins, tail⟩ := walk
    have head := edgeBound e u w joins
    have rem := ih tail
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Certify all simple paths at once by supplying one vertex potential for
each terminal source. This permits checking a concrete dual without an
enumeration of the path set. -/
theorem admissible_of_potentials (l : Fin G.nE → ℝ) (nn : ∀ e, 0 ≤ l e)
    (f : Terminal n m → Fin G.nV → ℝ)
    (edgeBound : ∀ t e u v, G.Joins e u v → f t v - f t u ≤ l e)
    (pin : ∀ s t, (dist s t : ℝ) ≤ f s (G.terminal t) - f s (G.terminal s)) :
    Admissible G l := by
  refine ⟨nn, fun p => ?_⟩
  rw [pathLength_eq_steps]
  exact (pin p.src p.dst).trans (potential_bound l (f p.src) (edgeBound p.src) _ p.walksTo)

private noncomputable def weightedLength (l : Fin G.nE → ℝ) (F : Stock G) : ℝ :=
  (F.map fun a => pathLength l a.1 * a.2).sum

private theorem interchange (l : Fin G.nE → ℝ) (F : Stock G) :
    weightedLength l F = ∑ e, l e * load F e := by
  induction F with
  | nil => simp [weightedLength, load]
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    change pathLength l p * w + weightedLength l F = _
    rw [ih]
    have one (e : Fin G.nE) : l e * load ((p,w)::F) e =
        (if p.uses e then l e else 0) * w + l e * load F e := by
      by_cases h : p.uses e = true <;> simp [load, h, mul_add]
    simp_rw [one]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl

private theorem value_le_weighted {l : Fin G.nE → ℝ} (adm : Admissible G l)
    (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2) : value F ≤ weightedLength l F := by
  induction F with
  | nil => simp [value, weightedLength]
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    change (dist p.src p.dst : ℝ) * w + value F ≤ pathLength l p * w + weightedLength l F
    exact add_le_add (mul_le_mul_of_nonneg_right (adm.2 p) (nn (p,w) (by simp)))
      (ih (fun q h => nn q (List.mem_cons_of_mem _ h)))

/-- Weak duality for nonnegative path weights at real capacities, including
the capacities obtained by varying the two color shares of a physical sleeve. -/
theorem realWeakDuality (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2) (C : Fin G.nE → ℝ)
    (cap : ∀ e, load F e ≤ C e) : value F ≤ ∑ e, l e * C e := by
  apply (value_le_weighted adm F nn).trans
  rw [interchange]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (cap e) (adm.1 e)

private theorem weighted_le_cost {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    {F : Stock G} (adm : Admissible G l) (feas : Feasible G c F) :
    weightedLength l F ≤ dualCost G c l := by
  rw [interchange]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (feas.2 e) (adm.1 e)

theorem weakDuality {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    {F : Stock G} (adm : Admissible G l) (feas : Feasible G c F) :
    value F ≤ dualCost G c l :=
  (value_le_weighted adm F feas.1).trans (weighted_le_cost adm feas)

theorem optimal_of_dual {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    {F : Stock G} (adm : Admissible G l) (feas : Feasible G c F)
    (tight : value F = dualCost G c l) : Optimal G c F :=
  ⟨feas, fun _ h => (weakDuality adm h).trans_eq tight.symm⟩

theorem full_of_positive_price {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    {F : Stock G} (adm : Admissible G l) (feas : Feasible G c F)
    (tight : value F = dualCost G c l) {e : Fin G.nE} (pos : 0 < l e) :
    load F e = (c e : ℝ) := by
  have h : weightedLength l F = dualCost G c l :=
    (weighted_le_cost adm feas).antisymm (tight ▸ value_le_weighted adm F feas.1)
  rw [interchange] at h
  have same := (Finset.sum_eq_sum_iff_of_le
    (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (feas.2 j) (adm.1 j))).mp h
  exact mul_left_cancel₀ pos.ne' (same e (Finset.mem_univ e))

private theorem tight_of_weighted_eq {l : Fin G.nE → ℝ} (adm : Admissible G l)
    (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2) (h : value F = weightedLength l F)
    (a : Route G × ℝ) (mem : a ∈ F) (pos : 0 < a.2) :
    pathLength l a.1 = (dist a.1.src a.1.dst : ℝ) := by
  induction F with
  | nil => simp at mem
  | cons b F ih =>
    have head := mul_le_mul_of_nonneg_right (adm.2 b.1) (nn b (by simp))
    have nn' : ∀ d ∈ F, 0 ≤ d.2 := fun d hd => nn d (List.mem_cons_of_mem _ hd)
    have tail := value_le_weighted adm F nn'
    change (dist b.1.src b.1.dst : ℝ) * b.2 + value F =
      pathLength l b.1 * b.2 + weightedLength l F at h
    rcases List.mem_cons.mp mem with ha | ha
    · subst a
      exact mul_right_cancel₀ pos.ne' (by linarith : pathLength l b.1 * b.2 = _)
    · exact ih nn' (by linarith) ha

theorem tight_of_positive_weight {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    {F : Stock G} (adm : Admissible G l) (feas : Feasible G c F)
    (tight : value F = dualCost G c l) (a : Route G × ℝ) (mem : a ∈ F)
    (pos : 0 < a.2) : pathLength l a.1 = (dist a.1.src a.1.dst : ℝ) :=
  tight_of_weighted_eq adm F feas.1
    ((value_le_weighted adm F feas.1).antisymm ((weighted_le_cost adm feas).trans_eq tight.symm))
    a mem pos

end Multiflow.DoubleClique
