import Multiflow.Model.Duality.DoubleCliquePinnedIntegerReduction
import Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion

/-! Physical unit expansion preserves every pinned cost as well as the
multiflow objective. Thus the general real-capacity duality theorem reduces
to the all-unit case with even degree at every vertex, terminals included. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open Finset
open private pinnedDuality_of_even_integer from Multiflow.Model.Duality.DoubleCliquePinnedIntegerReduction
open private all_one from Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion
variable {n m : ℕ}

private theorem pruned_cost (G : Network n m) (c : Fin G.nE → ℕ) (p : Pinned G) :
    pinnedCost (PrunedEdges.cap G c) (show Pinned (PrunedEdges.net G c) from p) = pinnedCost c p := by
  classical
  let cost (e : Fin G.nE) := lengthOf (G:=G) p.val e*(c e : ℝ)
  change (∑ j : Fin (PrunedEdges.net G c).nE, cost (PrunedEdges.original G c j)) = ∑ e, cost e
  apply (((Fintype.equivFin (PrunedEdges.Active G c)).sum_comp (fun j => cost (PrunedEdges.original G c j))).symm).trans
  simp only [PrunedEdges.original,Equiv.symm_apply_apply]
  have dead (j : {e : Fin G.nE // ¬0<c e}) : cost j.val=0 := by
    simp [cost,Nat.eq_zero_of_not_pos j.property]
  simpa only [dead,sum_const_zero,add_zero] using Fintype.sum_subtype_add_sum_subtype (fun e => 0<c e) cost

private theorem expanded_cost (G : Network n m) (c : Fin G.nE → ℕ) (p : Pinned G) :
    pinnedCost (UnitExpansion.cap G c) (show Pinned (UnitExpansion.net G c) from p) = pinnedCost c p := by
  let l := lengthOf (G:=G) p.val
  let fee (j : Fin (UnitExpansion.net G c).nE) := l (UnitExpansion.parent G c j)*(UnitExpansion.cap G c j : ℝ)
  change (∑ j, fee j) = ∑ e, l e*(c e:ℝ)
  apply (((Fintype.equivFin (UnitExpansion.Copies G c)).sum_comp fee).symm).trans
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases zero : c e=0
  · simp [fee,UnitExpansion.cap,UnitExpansion.parent,zero]
  · have pos : 1≤c e := Nat.pos_of_ne_zero zero
    simp [fee,UnitExpansion.cap,UnitExpansion.parent,UnitExpansion.Fiber,zero,max_eq_right pos,mul_comm]

/-- A real stock and pin of equal cost on each all-unit Eulerian multigraph
suffice for all capacities on all finite physical networks of these part sizes. -/
theorem pinnedDuality_of_unit_even
    (unit : ∀ (H : Network n m), (∀ v, Even (degree H (fun _ => 1) v)) →
      ∃ (F : Stock H) (p : Pinned H), Feasible H (fun _ => 1) F ∧ value F=pinnedCost (fun _ => 1) p)
    (G : Network n m) : PinnedDuality G := by
  apply pinnedDuality_of_even_integer (G:=G)
  intro c even
  let A := UnitExpansion.net G c
  let d := UnitExpansion.cap G c
  let H := SaturatedUnitExpansion.graph G c
  have he (v : Fin H.nV) : Even (degree H (fun _ => 1) v) := by
    change Even (degree (SaturatedUnitExpansion.graph G c) (fun _ => 1) v)
    rw [SaturatedUnitExpansion.degree_eq]
    exact even v
  obtain ⟨F,p,feas,eq⟩ := unit H he
  let pG : Pinned G := ⟨p.val,p.property⟩
  let pA : Pinned A := ⟨p.val,p.property⟩
  have one : pinnedCost (G:=H) (fun _ => 1) p = pinnedCost (G:=H) (PrunedEdges.cap A d) p :=
    congrArg (fun cap : Fin H.nE → ℕ => pinnedCost (G:=H) cap p) (all_one G c).symm
  have prune : pinnedCost (G:=H) (PrunedEdges.cap A d) p = pinnedCost (G:=A) d pA :=
    pruned_cost A d pA
  have copies : pinnedCost (G:=A) d pA = pinnedCost c pG := expanded_cost G c pG
  exact ⟨SaturatedUnitExpansion.project G c F,pG,SaturatedUnitExpansion.project_feasible G c F feas,
    (SaturatedUnitExpansion.project_value G c F).trans (eq.trans (one.trans (prune.trans copies)))⟩

end
end Multiflow.DoubleClique.Island
