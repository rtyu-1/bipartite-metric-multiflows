import Multiflow.Model.Duality.GammaDuality
import Multiflow.Existence.Reassembly.Stems
import Mathlib.Algebra.BigOperators.Fin

/-! # A minimum-cost Γ potential on the normalized graph -/
namespace Multiflow.Gamma
open Stems

/-- Map the old graph to the center and put each of the six fresh terminals
at its natural label. -/
def central (G : Instance) (v : Fin (attach G).nV) : Label :=
  Fin.addCases (motive := fun _ => Label) (fun _ : Fin G.nV => 0)
    (fun a : Fin 6 => Fin.addCases (motive := fun _ => Label)
      (naturalLabel false) (naturalLabel true) a) v

@[simp] theorem central_old (G : Instance) (v : Fin G.nV) : central G (old v) = 0 := by
  simp only [central, old, Fin.addCases_left]

theorem central_pinned (G : Instance) : NaturalPins (attach G) (central G) := by
  intro b i
  change central G (fresh G.nV (tag b i)) = _
  cases b <;> simp only [central, fresh, tag, Bool.false_eq_true, ↓reduceIte, Fin.addCases_left, Fin.addCases_right]

private theorem center_distance (G : Instance) (a : Fin 6) :
    dist 0 (central G (fresh G.nV a)) = 2 := by
  obtain ⟨b,i,rfl⟩ := tag_surj a
  change dist 0 (central G ((attach G).terminal b i)) = 2
  rw [central_pinned G]
  have tab : ∀ b : Bool, ∀ i : Fin 3, dist 0 (naturalLabel b i) = 2 := by decide
  exact tab b i

theorem six_degrees (G : Instance) :
    ∑ a, G.demandDegree (site G a) = 2 * (Commodity.all.map G.demand).sum := by
  let row (k : Commodity) (a : Fin 6) :=
    (if G.source k = site G a then G.demand k else 0) +
    (if G.target k = site G a then G.demand k else 0)
  have hrow (k : Commodity) : ∑ a, row k a = 2 * G.demand k := by
    simp only [row, ← site_start G, ← site_end G, (site_injective G).eq_iff]
    simp [Finset.sum_add_distrib, two_mul]
  change (∑ a, (Commodity.all.map (fun k => row k a)).sum) = _
  generalize Commodity.all = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, hrow, Nat.mul_add]

/-- The six private stems each have price two. All old supply edges have
price zero. This equality holds for every original input. -/
theorem central_cost (G : Instance) : mapCost (attach G) (central G) = targetCost G := by
  unfold mapCost
  refine Eq.trans (Fin.sum_univ_add (a := G.nE) (b := 6)
    (fun e => ((attach G).capacity e : ℝ) * edgePrice (central G) e)) ?_
  simp only [← old.eq_def, ← fresh.eq_def, cap_old, cap_fresh, edgePrice, edge_old,
    edge_fresh, central_old, center_distance, (dist_eq_zero 0 0).mpr rfl, Nat.cast_zero,
    mul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_mul]
  have deg : (∑ a, (G.demandDegree (site G a) : ℝ)) =
      2 * (Commodity.all.map fun k => (G.demand k : ℝ)).sum := by
    simp only [← Nat.cast_sum]
    rw [six_degrees]
    simp [Commodity.all]
  rw [deg]
  simp [targetCost]
  ring

/-- For a fractionally feasible normalized network the pinned minimum is
attained at the central map and equals four times the prescribed mass. -/
theorem central_minimum {G : Instance} (feasible : G.FractionallyFeasible)
    {f : Fin (attach G).nV → Label} (pin : NaturalPins (attach G) f) :
    mapCost (attach G) (central G) ≤ mapCost (attach G) f := by
  rw [central_cost]
  exact weak_duality (extend_fractional feasible) f pin

end Multiflow.Gamma
