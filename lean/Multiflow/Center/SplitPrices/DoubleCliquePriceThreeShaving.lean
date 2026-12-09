import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! A local diameter-three bound on original slack-two potentials permits
shaving two thirds of a physical ordinary edge. On this same perturbed
graph every tight potential gives the edge price zero or three. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset SitePrice
open PriceFour (price)
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} (B : CenterCase n m centerOrigin)

def capacity (c : Fin G.nE → ℕ) (e j : Fin G.nE) : ℝ := (c j : ℝ) - if j = e then 2/3 else 0

theorem fee_eq (c : Fin G.nE → ℕ) (e : Fin G.nE) (f : Pinned G) :
    fee (capacity c e) f = pinnedCost c f - (price f e : ℝ)/3 := by
  unfold fee capacity pinnedCost dualCost
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  change _ - ((price f e : ℝ)/2) * (2/3) = _
  ring

private theorem small_price (f : Pinned G) (e : Fin G.nE) : price f e ≤ 4 := by
  have h := length_le_two f.val e
  change (price f e : ℝ)/2 ≤ 2 at h
  exact_mod_cast (show (price f e : ℝ) ≤ 4 by linarith)

private theorem ceiling_nat : terminalCeiling B.G B.c = ((∑ t, degree B.G B.c (B.G.terminal t) : ℕ) : ℝ) := by
  simp [terminalCeiling]

def LocalBound (e : Fin B.G.nE) : Prop :=
  ∀ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 → price f e ≠ 4

theorem lower (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (bound : LocalBound B e) (f : Pinned B.G) :
    terminalCeiling B.G B.c ≤ fee (capacity B.c e) f := by
  rw [fee_eq]
  by_cases central : f = SaturatedCenter.pin B.G
  · subst f
    obtain ⟨F,valid,sat⟩ := B.saturated
    rw [(SaturatedCenter.pin_minimum F valid sat).2]
    simp [price,SaturatedCenter.pin_ordinary ord.1,SaturatedCenter.pin_ordinary ord.2,siteDist]
  have gap := B.price_gap f central
  have four := small_price f e
  by_cases first : pinnedCost B.c f = terminalCeiling B.G B.c + 1
  · have ne := bound f first
    have three : price f e ≤ 3 := by omega
    have rr : (price f e : ℝ) ≤ 3 := by exact_mod_cast three
    linarith
  · have strict := lt_of_le_of_ne gap (Ne.symm first)
    obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler B.c
      (fun v hv => by rw [B.normal.2 v hv]; decide) f
    rw [ceiling_nat,hk] at strict ⊢
    let q := ∑ t, degree B.G B.c (B.G.terminal t)
    have nq : q+1 < k := by exact_mod_cast strict
    have two : q+2 ≤ k := by omega
    have realTwo : (q:ℝ)+2 ≤ k := by exact_mod_cast two
    have rr : (price f e : ℝ) ≤ 4 := by exact_mod_cast four
    change (q:ℝ) ≤ _
    linarith

theorem cap_nonneg (e j : Fin B.G.nE) : 0 ≤ capacity B.c e j := by
  by_cases h : j=e <;> norm_num [capacity,h,B.one]

theorem saturated_stock (dual : PinnedDuality B.G) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (bound : LocalBound B e) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ j, load F j ≤ capacity B.c e j := by
  obtain ⟨F,g,nn,loads,tight⟩ := dual (capacity B.c e) (cap_nonneg B e)
  have feas : Feasible B.G B.c F := ⟨nn,fun j => (loads j).trans
    (sub_le_self _ (by split <;> norm_num))⟩
  have full := (value_le_ceiling feas).antisymm ((lower B e ord bound g).trans_eq tight.symm)
  exact ⟨F,feas,(ceiling_iff_saturated feas).mp full,loads⟩

/-- Restoring two thirds of a unit adds one third of the doubled
edge price. The unperturbed optimum and every pin price are integral. -/
theorem tight_price (e : Fin B.G.nE) (f : Pinned B.G)
    (tight : fee (capacity B.c e) f = terminalCeiling B.G B.c) :
    price f e = 0 ∨ price f e = 3 := by
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler B.c
    (fun v hv => by rw [B.normal.2 v hv]; decide) f
  let q := ∑ t, degree B.G B.c (B.G.terminal t)
  rw [fee_eq,hk,ceiling_nat] at tight
  change (k:ℝ) - _ / 3 = (q:ℝ) at tight
  have eq : price f e + 3 * q = 3 * k := by
    exact_mod_cast (show (price f e : ℝ) + 3 * (q:ℝ) = 3 * (k:ℝ) by linarith)
  have := small_price f e
  omega

theorem tight_of_three (e : Fin B.G.nE) (f : Pinned B.G)
    (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (pf : price f e = 3) :
    fee (capacity B.c e) f = terminalCeiling B.G B.c := by rw [fee_eq,hf,pf]; push_cast; ring

theorem tight_stock (e : Fin B.G.nE) (F : Stock B.G) (feas : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (cap : ∀ j, load F j ≤ capacity B.c e j)
    (f : Pinned B.G) (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (pf : price f e = 3) :
    load F e = 1/3 ∧ ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst := by
  have tight : value F = fee (capacity B.c e) f :=
    ((ceiling_iff_saturated feas).mpr sat).trans (tight_of_three B e f hf pf).symm
  have adm := pinned_admissible f.val f.property
  have eq : value F = weightedLength (lengthOf f.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,tight]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cap j) (adm.1 j))
  have pricePos : 0 < lengthOf f.val e := by change 0 < (price f e : ℝ) / 2; rw [pf]; norm_num
  have used : load F e = capacity B.c e e := by
    apply (cap e).antisymm
    by_contra! less
    exact pricePos.ne' (zero_price_of_slack _ adm F feas.1 _ cap tight less)
  exact ⟨by rw [used]; norm_num [capacity,B.one],tight_of_weighted_eq adm F feas.1 eq⟩

theorem meet_price (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (bound : LocalBound B e)
    (f g : Pinned B.G) (hf : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (hg : pinnedCost B.c g = terminalCeiling B.G B.c + 1) (pf : price f e = 3) (pg : price g e = 3) :
    price (pinMeet f g) e = 0 ∨ price (pinMeet f g) e = 3 :=
  tight_price B e _ (tight_uncross _ (cap_nonneg B e) f g _ (lower B e ord bound)
    (tight_of_three B e f hf pf) (tight_of_three B e g hg pg)).1

end
end Multiflow.DoubleClique.Island.PriceThree
