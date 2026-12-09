import Multiflow.Center.Configuration.DoubleCliqueNoPriceFour
import Multiflow.Existence.Splitting.DoubleCliqueShavingRegion

/-! Under the central hypotheses any distribution of two thirds of a
unit of ordinary capacity can be removed. For a pair of physical edges,
two fifths on each is feasible exactly when no slack-two potential prices
both edges three. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
open scoped Classical
open Finset PriceFour ShavingRegion
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem CenterCase.price_at_most_three (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) : price f e ≤ 3 := by
  have le := length_le_two f.val e
  change (price f e : ℝ)/2 ≤ 2 at le
  have hi : price f e ≤ 4 := by exact_mod_cast (show (price f e : ℝ) ≤ 4 by linarith)
  have ne := B.no_price_four dual f slack e oe
  omega

theorem CenterCase.two_thirds_budget (dual : ∀ H : Network n m, PinnedDuality H)
    (δ : Fin B.G.nE → ℝ) (nonneg : ∀ e, 0 ≤ δ e)
    (ordinary : ∀ e, 0 < δ e → IsOrdinaryEdge B.G e) (total : ∑ e, δ e ≤ 2/3) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ (B.c e : ℝ) - δ e := by
  apply (ShavingRegion.exact B (dual _) δ nonneg ordinary (by linarith)).mpr
  intro g gs
  calc
    charge B δ g ≤ ∑ e, (3/2:ℝ) * δ e := by
      apply sum_le_sum
      intro e _
      rcases (nonneg e).eq_or_lt with h|h
      · rw [←h,mul_zero,mul_zero]
      · apply mul_le_mul_of_nonneg_right _ h.le
        change (price g e : ℝ)/2 ≤ 3/2
        have le : (price g e : ℝ) ≤ 3 := by exact_mod_cast B.price_at_most_three dual g gs e (ordinary e h)
        linarith
    _ = (3/2) * ∑ e, δ e := (Finset.mul_sum ..).symm
    _ ≤ 1 := by linarith

theorem CenterCase.two_fifths_iff (dual : ∀ H : Network n m, PinnedDuality H)
    (e j : Fin B.G.nE) (ne : e ≠ j) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j) :
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F e ≤ 3/5 ∧ load F j ≤ 3/5) ↔
    ∀ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 →
      ¬ (price f e = 3 ∧ price f j = 3) := by
  classical
  constructor
  · rintro ⟨F,valid,sat,capE,capJ⟩ f slack ⟨pe,pj⟩
    let δ (k : Fin B.G.nE) : ℝ := (if k=e then 2/5 else 0) + (if k=j then 2/5 else 0)
    have nn k : 0 ≤ δ k := by dsimp [δ]; positivity
    have ord k (h : 0 < δ k) : IsOrdinaryEdge B.G k := by
      by_cases a : k=e
      · exact a ▸ oe
      by_cases b : k=j
      · exact b ▸ oj
      simp [δ,a,b] at h
    have total : ∑ k, δ k ≤ 1 := by norm_num [δ,Finset.sum_add_distrib]
    have cap k : load F k ≤ (B.c k : ℝ) - δ k := by
      by_cases a : k=e
      · subst k; norm_num [δ,ne,B.one]; linarith
      by_cases b : k=j
      · subst k; norm_num [δ,ne.symm,B.one]; linarith
      simpa [δ,a,b] using valid.2 k
    have paid := ((ShavingRegion.exact B (dual _) δ nn ord total).mp ⟨F,valid,sat,cap⟩) f slack
    simp [charge,δ,mul_add,mul_ite,Finset.sum_add_distrib] at paid
    change ((price f e : ℝ)/2)*(2/5) + ((price f j : ℝ)/2)*(2/5) ≤ 1 at paid
    norm_num [pe,pj] at paid
  · intro sep
    apply two_fifths B (dual _) e j ne oe oj
    intro f hs
    have a := B.price_at_most_three dual f hs e oe
    have b := B.price_at_most_three dual f hs j oj
    have h := sep f hs
    omega

end Multiflow.DoubleClique.Island
