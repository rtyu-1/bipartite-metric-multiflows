import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoad
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReward

/-! Bound the actual list of parsed rows by the local fragment charges.
A route obtained by erasing a walk can only use physical edges which
occurred in that walk. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open Sewing
variable {n m a : ℕ} {G : Network n m}

private def selectedStart (D : Diagram G a) (p : End a) : Option (Start D) :=
  if free : D.seam p = none then
    if chosen : number p < number (partner D ⟨p,free⟩).val then some ⟨⟨p,free⟩,chosen⟩ else none
  else none

private theorem selectedStart_at {D : Diagram G a} {p : End a} {q : Start D}
    (h : selectedStart D p = some q) : q.val.val = p := by
  unfold selectedStart at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  rfl

private def atomsAt (D : Diagram G a) (p : End a) : Finset (Fin a) :=
  match selectedStart D p with
  | none => ∅
  | some q => q.chain.atoms.toFinset

private theorem atomsAt_disjoint (D : Diagram G a) {p q : End a} (different : p ≠ q) :
    Disjoint (atomsAt D p) (atomsAt D q) := by
  classical
  cases hp : selectedStart D p with
  | none => simp [atomsAt,hp]
  | some u =>
    cases hq : selectedStart D q with
    | none => simp [atomsAt,hq]
    | some v =>
      simp only [atomsAt,hp,hq]
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have e := u.eq_of_shared v (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
      exact different ((selectedStart_at hp).symm.trans (e ▸ selectedStart_at hq))

private theorem ends_distinct (a : ℕ) : (ends a).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => by simp,?_⟩
  apply (List.nodup_finRange a).imp
  intro i j ne
  intro x hx hy
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [ne] at hy
  · simp only [List.mem_singleton] at hx
    subst x
    simp [ne] at hy

/-- The original-edge indicator cost. -/
def edgePrice (e f : Fin G.nE) : ℕ := if f = e then 1 else 0

private theorem paid_of_mem {u v : Fin G.nV} (w : Sewing.Walk G u v)
    (e : Fin G.nE) (h : e ∈ w.steps.map Prod.fst) : 1 ≤ w.price (edgePrice (G := G) e) := by
  induction w with
  | nil => simp [Walk.steps] at h
  | cons f adj rest ih =>
    rcases List.mem_cons.mp h with same | tail
    · simp [Walk.price,edgePrice,same]
    · exact (ih tail).trans (Nat.le_add_left _ _)

namespace Input
variable (A : Input G a)

/-- Twice the load in emitted path-count units is bounded by the fragment
cost. A physical capacity test on that cost is therefore sufficient. -/
theorem countedPaths_load (ok : A.valid = true) (e : Fin G.nE) :
    2 * RawPaths.loadUnits (A.countedPaths ok) e ≤
      ∑ i, (A.diagram ok).fragmentCost (edgePrice (G := G) e) i := by
  classical
  let D := A.diagram ok
  let cost := D.fragmentCost (edgePrice (G := G) e)
  let fee (r : Route G) : ℕ := if r.uses e then 1 else 0
  let allowance (p : End a) := ∑ i ∈ atomsAt D p, cost i
  have per (p : End a) (r : Route G) (h : A.selectedRoute ok p = some r) : 2*fee r ≤ allowance p := by
    by_cases used : r.uses e = true
    · obtain ⟨free,chosen,emit⟩ := A.selectedRoute_some h
      let s : Start D := ⟨⟨p,free⟩,chosen⟩
      have selected : selectedStart D p = some s := by
        have seam : D.seam p = none := free
        simp only [selectedStart,dif_pos seam,dif_pos s.property,s]
      have sub := (Journey.emit_spec A _ _ emit).2.2
      have mem : e ∈ r.steps.map Prod.fst := by simpa [Route.uses] using used
      have lower := paid_of_mem s.chain.walk e ((sub.map Prod.fst).subset mem)
      have charged := s.walk_cost (edgePrice (G := G) e)
      simp only [allowance,atomsAt,selected,fee,used,ite_true]
      change 2*1 ≤ ∑ i ∈ s.chain.atoms.toFinset, D.fragmentCost (edgePrice (G := G) e) i
      rw [← charged]
      exact Nat.mul_le_mul_left 2 lower
    · simp [fee,used]
  have cap (ps : List (End a)) :
      2 * ((ps.filterMap (A.selectedRoute ok)).map fee).sum ≤ (ps.map allowance).sum := by
    induction ps with
    | nil => simp
    | cons p xs ih =>
      cases h : A.selectedRoute ok p with
      | none => simpa [h] using ih.trans (Nat.le_add_left _ (allowance p))
      | some r =>
        simpa [h,Nat.mul_add] using Nat.add_le_add (per p r h) ih
  have first := cap (ends a)
  change 2 * RawPaths.loadUnits (A.countedPaths ok) e ≤ ∑ i, cost i
  simp only [RawPaths.loadUnits,countedPaths,List.map_map,Function.comp_def] 
  apply first.trans
  rw [← List.sum_toFinset allowance (ends_distinct a)]
  unfold allowance
  rw [← Finset.sum_biUnion (fun p _ q _ h => atomsAt_disjoint D h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Input
end Multiflow.DoubleClique.Island.Frozen.WalkTrace
