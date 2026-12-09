import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! The exact region of simultaneous ordinary-edge shaves of total at
most one is cut out by the original slack-two potentials alone. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ShavingRegion
noncomputable section
open scoped Classical
open Finset
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

def charge (δ : Fin B.G.nE → ℝ) (f : Pinned B.G) := ∑ e, lengthOf f.val e * δ e

private theorem reprice (δ : Fin B.G.nE → ℝ) (f : Pinned B.G) :
    SitePrice.fee (fun e => (B.c e : ℝ) - δ e) f = pinnedCost B.c f - charge B δ f := by
  simp [SitePrice.fee,pinnedCost,dualCost,charge,mul_sub,Finset.sum_sub_distrib]

theorem exact (dual : PinnedDuality B.G) (δ : Fin B.G.nE → ℝ) (nn : ∀ e, 0 ≤ δ e)
    (ord : ∀ e, 0 < δ e → IsOrdinaryEdge B.G e) (total : ∑ e, δ e ≤ 1) :
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
       ∀ e, load F e ≤ (B.c e : ℝ) - δ e) ↔
    ∀ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 → charge B δ f ≤ 1 := by
  constructor
  · rintro ⟨F,valid,sat,cap⟩ f hf
    have h := realWeakDuality _ (pinned_admissible f.val f.property) F valid.1 _ cap
    change value F ≤ SitePrice.fee _ f at h
    rw [reprice,(ceiling_iff_saturated valid).mpr sat,hf] at h
    linarith
  · intro rows
    have nonneg e : 0 ≤ (B.c e : ℝ) - δ e := by
      have h := (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ e)).trans total
      rw [B.one]; norm_num; linarith
    obtain ⟨F,f,nf,cap,tight⟩ := dual _ nonneg
    have valid : Feasible B.G B.c F := ⟨nf,fun e => (cap e).trans (sub_le_self _ (nn e))⟩
    change value F = SitePrice.fee _ f at tight
    rw [reprice] at tight
    have full : terminalCeiling B.G B.c ≤ value F := by
      by_cases cen : f = SaturatedCenter.pin B.G
      · subst f
        have noCharge : charge B δ (SaturatedCenter.pin B.G) = 0 := by
          apply Finset.sum_eq_zero
          intro e _
          rcases (nn e).eq_or_lt with h|h
          · rw [←h,mul_zero]
          · have o := ord e h
            simp [lengthOf,SaturatedCenter.pin_ordinary o.1,SaturatedCenter.pin_ordinary o.2,siteDist]
        obtain ⟨S,feas,sat⟩ := B.saturated
        rw [(SaturatedCenter.pin_minimum S feas sat).2,noCharge,sub_zero] at tight
        exact tight.symm.le
      have gap := B.price_gap f cen
      by_cases first : pinnedCost B.c f = terminalCeiling B.G B.c + 1
      · linarith [rows f first]
      have two : terminalCeiling B.G B.c + 2 ≤ pinnedCost B.c f := by
        obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler B.c
          (fun v h => by rw [B.normal.2 v h]; decide) f
        let q := ∑ t, degree B.G B.c (B.G.terminal t)
        have hq : terminalCeiling B.G B.c = (q:ℝ) := by simp [terminalCeiling,q]
        have lt := lt_of_le_of_ne gap (Ne.symm first)
        rw [hq,hk] at lt ⊢
        have small : q+1 < k := by exact_mod_cast lt
        exact_mod_cast (show q+2 ≤ k by omega)
      have bounded : charge B δ f ≤ 2 := calc
        _ ≤ ∑ e, 2 * δ e := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (length_le_two f.val e) (nn e))
        _ = 2 * ∑ e, δ e := (Finset.mul_sum ..).symm
        _ ≤ 2 := by linarith
      linarith
    exact ⟨F,valid,(ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm full),cap⟩

/-- Up to two fifths can be removed from each of two specified edges
if no original slack-two row gives them total doubled price above five. -/
theorem two_fifths (dual : PinnedDuality B.G) (e j : Fin B.G.nE) (ne : e ≠ j)
    (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (joint : ∀ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 →
      PriceFour.price f e + PriceFour.price f j ≤ 5) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F e ≤ 3/5 ∧ load F j ≤ 3/5 := by
  let δ (k : Fin B.G.nE) : ℝ := (if k=e then 2/5 else 0) + (if k=j then 2/5 else 0)
  have nn k : 0 ≤ δ k := by dsimp [δ]; positivity
  have ord k (h : 0 < δ k) : IsOrdinaryEdge B.G k := by
    by_cases l : k=e
    · exact l ▸ oe
    by_cases r : k=j
    · exact r ▸ oj
    simp [δ,l,r] at h
  have total : ∑ k, δ k ≤ 1 := by simp [δ,Finset.sum_add_distrib]; norm_num
  obtain ⟨F,valid,sat,cap⟩ := (exact B dual δ nn ord total).mpr (fun f hf => by
    have sum : (PriceFour.price f e : ℝ) + PriceFour.price f j ≤ 5 := by exact_mod_cast joint f hf
    simp [charge,δ,mul_add,Finset.sum_add_distrib,mul_ite]
    change ((PriceFour.price f e : ℝ)/2) * (2/5) + ((PriceFour.price f j : ℝ)/2) * (2/5) ≤ 1
    linarith)
  refine ⟨F,valid,sat,?_,?_⟩
  · have h := cap e; norm_num [δ,ne,B.one] at h; linarith
  · have h := cap j; norm_num [δ,ne.symm,B.one] at h; linarith

end
end Multiflow.DoubleClique.Island.ShavingRegion
