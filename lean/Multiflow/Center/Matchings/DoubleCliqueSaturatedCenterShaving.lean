import Multiflow.Center.Configuration.DoubleCliqueUniqueCenterObstruction
import Batteries.Tactic.OpenPrivate

/-! A unique center minimum has an integer gap to every other pin.
A simultaneous reduction of ordinary capacities with total at most one half
does not change the saturated optimum or any terminal supply. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ}

/-- At the unperturbed integer capacities, every pin other than the center
costs at least one full objective unit above the terminal ceiling. -/
theorem CenterCase.price_gap (B : CenterCase n m centerOrigin)
    (f : Pinned B.G) (ne : f ≠ SaturatedCenter.pin B.G) :
    terminalCeiling B.G B.c + 1 ≤ pinnedCost B.c f := by
  obtain ⟨S,valid,sat⟩ := B.saturated
  obtain ⟨min,eq⟩ := SaturatedCenter.pin_minimum S valid sat
  have bound := (mem_minimizers B.c _).1 min
  have lt : pinnedCost B.c (SaturatedCenter.pin B.G) < pinnedCost B.c f := by
    apply lt_of_le_of_ne (bound f)
    intro same
    have best : f ∈ minimizers B.G B.c :=
      (mem_minimizers B.c f).2 (fun g => same ▸ bound g)
    rw [B.uniquePin,Finset.mem_singleton] at best
    exact ne best
  have euler : InnerEuler B.G B.c := by
    intro v ord
    rw [B.normal.2 v ord]
    exact ⟨2,rfl⟩
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler B.c euler (SaturatedCenter.pin B.G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler B.c euler f
  rw [ha,hb] at lt
  rw [← eq,ha,hb]
  have less : a < b := by exact_mod_cast lt
  exact_mod_cast Nat.succ_le_of_lt less

/-- The canonical pin is still a minimizing potential at the full real
perturbation, including its boundary where another pin might tie. -/
theorem CenterCase.shaved_prices (B : CenterCase n m centerOrigin)
    (δ : Fin B.G.nE → ℝ) (positive : ∀ e, 0 ≤ δ e)
    (ordinary : ∀ e, 0 < δ e → IsOrdinaryEdge B.G e) (budget : ∑ e, δ e ≤ 1/2) :
    (∑ e, lengthOf (SaturatedCenter.pin B.G).val e * ((B.c e : ℝ) - δ e)) = terminalCeiling B.G B.c ∧
    ∀ f : Pinned B.G, terminalCeiling B.G B.c ≤ ∑ e, lengthOf f.val e * ((B.c e : ℝ) - δ e) := by
  let reduced (f : Pinned B.G) := ∑ e, lengthOf f.val e * ((B.c e : ℝ) - δ e)
  let loss (f : Pinned B.G) := ∑ e, lengthOf f.val e * δ e
  have reprice (f : Pinned B.G) : reduced f = pinnedCost B.c f - loss f := by
    simp only [reduced,loss,pinnedCost,dualCost,mul_sub,Finset.sum_sub_distrib]
  have zero : loss (SaturatedCenter.pin B.G) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rcases (positive e).eq_or_lt with eq|pos
    · simp [← eq]
    · have ord := ordinary e pos
      simp [lengthOf,SaturatedCenter.pin_ordinary ord.1,SaturatedCenter.pin_ordinary ord.2,siteDist]
  have small (f : Pinned B.G) : loss f ≤ 1 := by
    calc
      _ ≤ ∑ e, 2 * δ e := Finset.sum_le_sum (fun e _ =>
        mul_le_mul_of_nonneg_right (length_le_two f.val e) (positive e))
      _ = 2 * ∑ e, δ e := (Finset.mul_sum ..).symm
      _ ≤ 1 := by linarith
  obtain ⟨S,valid,sat⟩ := B.saturated
  have top : reduced (SaturatedCenter.pin B.G) = terminalCeiling B.G B.c := by
    rw [reprice,zero,sub_zero,(SaturatedCenter.pin_minimum S valid sat).2]
  refine ⟨top,?_⟩
  intro f
  change _ ≤ reduced f
  by_cases eq : f = SaturatedCenter.pin B.G
  · rw [eq,top]
  · rw [reprice]
    linarith [B.price_gap f eq,small f]

/-- All prescribed reductions are realized by one real saturated stock.
The original unit capacities and the capacity bound on the total shave
also guarantee that every perturbed capacity is nonnegative. -/
theorem CenterCase.saturated_after_shaving (B : CenterCase n m centerOrigin)
    (dual : PinnedDuality B.G) (δ : Fin B.G.nE → ℝ) (positive : ∀ e, 0 ≤ δ e)
    (ordinary : ∀ e, 0 < δ e → IsOrdinaryEdge B.G e) (budget : ∑ e, δ e ≤ 1/2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      value F = terminalCeiling B.G B.c ∧ ∀ e, load F e ≤ (B.c e : ℝ) - δ e := by
  let cap (e : Fin B.G.nE) := (B.c e : ℝ) - δ e
  have validCap (e : Fin B.G.nE) : 0 ≤ cap e := by
    have term : δ e ≤ ∑ j, δ j :=
      Finset.single_le_sum (fun j _ => positive j) (Finset.mem_univ e)
    simp only [cap,B.one,Nat.cast_one]
    linarith
  obtain ⟨F,f,nn,loads,tight⟩ := dual cap validCap
  have feasible : Feasible B.G B.c F := ⟨nn,fun e => (loads e).trans (sub_le_self _ (positive e))⟩
  have high := (B.shaved_prices δ positive ordinary budget).2 f
  have val : value F = terminalCeiling B.G B.c :=
    (value_le_ceiling feasible).antisymm (high.trans_eq tight.symm)
  exact ⟨F,feasible,(ceiling_iff_saturated feasible).mp val,val,loads⟩

theorem CenterCase.half_slack_on_edge (B : CenterCase n m centerOrigin) (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (ordinary : IsOrdinaryEdge B.G e) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e ≤ 1/2 := by
  let δ (j : Fin B.G.nE) : ℝ := if j = e then 1/2 else 0
  have pos (j : Fin B.G.nE) : 0 ≤ δ j := by unfold δ; split <;> norm_num
  have supp (j : Fin B.G.nE) (p : 0 < δ j) : IsOrdinaryEdge B.G j := by
    by_cases eq : j = e
    · exact eq ▸ ordinary
    · simp [δ,eq] at p
  obtain ⟨F,hf,sat,_,loads⟩ := B.saturated_after_shaving dual δ pos supp (by simp [δ])
  refine ⟨F,hf,sat,?_⟩
  have bound := loads e
  norm_num [δ,B.one] at bound
  exact bound

end
end Multiflow.DoubleClique.Island

