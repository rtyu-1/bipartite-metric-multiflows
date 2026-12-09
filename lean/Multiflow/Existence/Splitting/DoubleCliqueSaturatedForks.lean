import Multiflow.Existence.Reductions.DoubleCliqueSaturatedObstruction
import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionFork
import Batteries.Tactic.OpenPrivate

/-! Lossless splitting at an ordinary vertex in the terminal-saturated model.
Actual grid stocks descend by expanding physical walks. The terminal ceiling
is unchanged because splitting retains every true terminal and its degree. -/
namespace Multiflow.DoubleClique.Island
open Sewing CornerPackets
variable {n m r k : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

namespace WalkExpansion
open private packet_list from Multiflow.Existence.Reductions.DoubleCliqueNaturalReduction

/-- Expand a grid stock by replacing each child edge with its physical parent walk.
The list of route pieces has at least the original reward. -/
theorem project_grid_stock (L : WalkExpansion G H) (hk : 0 < k)
    (c : Fin G.nE → ℕ) (d : Fin H.nE → ℕ)
    (capacity : ∀ e, ∑ j, d j * L.traversals j e ≤ c e)
    (J : Stock H) (valid : Feasible H d J) (grid : OnGrid k J) :
    ∃ F : Stock G, Feasible G c F ∧ value J ≤ value F ∧ OnGrid k F := by
  obtain ⟨P,_,loads,reward⟩ := grid_edge_copies hk J grid
  obtain ⟨R,cap,gain⟩ := packet_list L P
  have each (j : Fin H.nE) : (P.map (hit · j)).sum ≤ k * d j := by
    have cnt (ps : List (Route H)) : (ps.map (hit · j)).sum = (ps.filter (·.uses j)).length := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        by_cases h : p.uses j = true <;> simp [hit,h,Nat.add_comm] at ih ⊢ <;> exact ih
    rw [cnt]
    exact_mod_cast (loads j).le.trans (mul_le_mul_of_nonneg_left (valid.2 j) (Nat.cast_nonneg k))
  have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨unitStock k R,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact (one_div_pos.mpr pos).le
  · intro e
    apply (unitStock_load k R e).trans
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm]
    have bound : bill R e ≤ k * c e := calc
      _ ≤ _ := cap e
      _ ≤ ∑ j, (k * d j) * L.traversals j e :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (each j)
      _ = k * (∑ j, d j * L.traversals j e) := by simp [Nat.mul_assoc,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (capacity e)
    exact_mod_cast bound
  · rw [unitStock_value,le_div_iff₀ pos,mul_comm]
    exact reward.symm.le.trans (by exact_mod_cast gain)
  · intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨1,by simp [pos.ne']⟩

theorem project_saturated_grid (L : WalkExpansion G H) (hk : 0 < k)
    (c : Fin G.nE → ℕ) (d : Fin H.nE → ℕ)
    (capacity : ∀ e, ∑ j, d j * L.traversals j e ≤ c e)
    (term : ∀ t, degree H d (H.terminal t) = degree G c (G.terminal t))
    (J : Stock H) (valid : Feasible H d J) (sat : SaturatedPairing H d J) (grid : OnGrid k J) :
    ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F := by
  obtain ⟨F,hf,gain,fg⟩ := L.project_grid_stock hk c d capacity J valid grid
  have eq : terminalCeiling H d = terminalCeiling G c := by simp only [terminalCeiling,term]
  refine ⟨F,hf,(ceiling_iff_saturated hf).mp ((value_le_ceiling hf).antisymm ?_),fg⟩
  rwa [(ceiling_iff_saturated valid).mpr sat,eq] at gain
end WalkExpansion

namespace ForkRows
variable (D : ForkRows r G c v)

theorem supply_eq (t : Terminal n m) :
    degree D.network D.capacity (D.network.terminal t) = degree G c (G.terminal t) := by
  rw [D.degree_preserved,D.expansion.terminal]

/-- A real child stock attaining a parent price saturates individually at
every terminal, since the parent already has a real saturated stock. -/
theorem saturated_of_lossless (f : Pinned G) (F : Stock G) (hf : Feasible G c F)
    (sat : SaturatedPairing G c F) (S : Stock D.network) (hs : Feasible D.network D.capacity S)
    (lossless : pinnedCost c f ≤ value S) : SaturatedPairing D.network D.capacity S := by
  have lower := (weakDuality (pinned_admissible f.val f.property) hf).trans lossless
  have eq : terminalCeiling D.network D.capacity = terminalCeiling G c := by
    simp only [terminalCeiling,D.supply_eq]
  apply (ceiling_iff_saturated hs).mp
  apply (value_le_ceiling hs).antisymm
  rwa [eq,← (ceiling_iff_saturated hf).mpr sat]

theorem project_saturated_grid (hk : 0 < k) (S : Stock D.network)
    (hs : Feasible D.network D.capacity S) (sat : SaturatedPairing D.network D.capacity S)
    (grid : OnGrid k S) : ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F :=
  D.expansion.project_saturated_grid hk c D.capacity D.capacity_account D.supply_eq S hs sat grid

end ForkRows

variable {supply : Terminal n m → ℕ}
/-- Every physical row splitting in a fixed-supply minimum has a strict
real objective gap, with respect to every pinned parent price. -/
theorem MinimalCenterFailure.fork_gap (B : MinimalCenterFailure n m supply)
    {v : Fin B.G.nV} {r : ℕ} (D : ForkRows r B.G B.c v) (f : Pinned B.G) (S : Stock D.network)
    (valid : Feasible D.network D.capacity S) : value S < pinnedCost B.c f := by
  by_contra! lossless
  obtain ⟨F,hf,sat⟩ := B.realSaturation
  have childSat := D.saturated_of_lossless f F hf sat S valid lossless
  obtain ⟨J,hj,sj,gj⟩ := B.smaller D.network D.capacity
    (D.unitFour B.normal.1 (fun u _ => B.normal.2 u))
    (fun t => (D.supply_eq t).trans (B.profile t))
    ((lt_or_eq_of_le D.ordinaryMass_le).imp id (fun eq => ⟨eq,D.fewer_vertices⟩)) S valid childSat
  exact B.noHalfSaturation (D.project_saturated_grid (by decide : 0 < 2) J hj sj gj)

theorem MinimalCenterFailure.no_single_fork (B : MinimalCenterFailure n m supply)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G) (hf : f ∈ minimizers B.G B.c)
    (v : Fin B.G.nV) : ¬ SingleSplittableFork B.G B.c v := by
  intro one
  obtain ⟨D,S,hs,lossless⟩ := naturalFork_of_single dual f hf one
  exact (not_le_of_gt (B.fork_gap D.asRows f S hs)) lossless

end Multiflow.DoubleClique.Island

