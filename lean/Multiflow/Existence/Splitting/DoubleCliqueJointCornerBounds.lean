import Multiflow.Model.Duality.DoubleCliqueRealPriceSegment
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners

/-! Joint interpolation at both ends of one price-four edge. The two
prefix bounds share the same length-four geodesic, even if the positive
paths witnessing the four individual turns are different. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset ShavingRegion
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G : Network n m} (B : CenterCase n m centerOrigin)

private def atEdge {N : ℕ} (e : Fin N) (v : ℝ) (j : Fin N) : ℝ := if j=e then v else 0

private def paired {N : ℕ} (l : Bool → Bool → Fin N) (u v : ℝ) (j : Fin N) : ℝ :=
  (atEdge (l false false) u j + atEdge (l false true) v j) +
  (atEdge (l true false) u j + atEdge (l true true) v j)

private theorem edge_loss (e : Fin G.nE) (u : ℝ) (g : Pinned G) :
    loss G (atEdge e u) g = (price g e : ℝ)/2*u := by simp [loss,atEdge,mul_ite,lengthOf,price]

private theorem paired_loss (l : Bool → Bool → Fin G.nE) (u v : ℝ) (g : Pinned G) :
    loss G (paired l u v) g =
      u/2 * ((price g (l false false) : ℝ) + price g (l true false)) +
      v/2 * ((price g (l false true) : ℝ) + price g (l true true)) := by
  simp [loss,paired,atEdge,mul_add,mul_ite,Finset.sum_add_distrib,lengthOf,price]; ring

private theorem linear_loss (a d : Fin G.nE → ℝ) (t : ℝ) (f : Pinned G) :
    loss G (interpolate (G:=G) a d t) f = loss G a f + t * loss G d f := by
  simp [loss,interpolate,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

set_option maxHeartbeats 1200000 in
/-- At either end the first ordinary leg is chosen independently.
There is one original stock in which the shared edge and both chosen
legs simultaneously have load at most one half. -/
theorem joint_half_of_prefixes (dual : PinnedDuality B.G) (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e)
    (l : Bool → Bool → Fin B.G.nE) (away : ∀ b k, l b k ≠ e)
    (ord : ∀ b k, IsOrdinaryEdge B.G (l b k))
    (zeros : ∀ g : Pinned B.G, pinnedCost B.c g = terminalCeiling B.G B.c + 1 → price g e = 4 →
      ∀ b k, price g (l b k) = 0)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4)
    (prefixBound : ∀ (F : Stock B.G) (g : Pinned B.G), Feasible B.G B.c F → SaturatedPairing B.G B.c F →
      load F e = 1/2 → (∀ b k, load F (l b k) < 1) →
      (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) →
      (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst) →
      ∃ α β : ℕ, α + price g e + β = 4 ∧ (∀ k, price g (l false k) ≤ α) ∧ (∀ k, price g (l true k) ≤ β)) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F e ≤ 1/2 ∧ load F (l false false) ≤ 1/2 ∧ load F (l true false) ≤ 1/2 := by
  classical
  let a := atEdge e (1/2)
  let d := paired l (15/32) (1/32)
  let c' := paired l (1/2) 0
  let gap (g : Pinned B.G) := pinnedCost B.c g - terminalCeiling B.G B.c
  have A (g : Pinned B.G) : loss B.G a g = (price g e : ℝ)/4 := by rw [edge_loss]; ring
  have D (g : Pinned B.G) : loss B.G d g = (15*((price g (l false false) : ℝ) + price g (l true false)) +
      ((price g (l false true) : ℝ) + price g (l true true)))/64 := by rw [paired_loss]; ring
  have C (g : Pinned B.G) : loss B.G c' g = ((price g (l false false) : ℝ) + price g (l true false))/4 := by
    rw [paired_loss]; ring
  have zeroCost (g : Pinned B.G) (zero : ∀ b k, price g (l b k)=0) : loss B.G d g=0 := by simp [D,zero]
  have an j : 0 ≤ a j := by dsimp [a,atEdge]; split <;> norm_num
  have dn j : 0 ≤ d j := by dsimp [d,paired,atEdge]; split_ifs <;> norm_num
  have safe (u v : ℝ) (nonu : 0 ≤ u) (nonv : 0 ≤ v) (total : 2*(u+v) ≤ 1) (j) :
      a j + paired l u v j ≤ B.c j := by
    rw [B.one,Nat.cast_one]; by_cases h : j=e
    · subst j; norm_num [a,paired,atEdge,fun b k => Ne.symm (away b k)]
    · simp only [a,atEdge,if_neg h,zero_add]
      unfold paired atEdge
      split_ifs <;> linarith
  have dleg b k : (1:ℝ)/32 ≤ d (l b k) := by
    cases b <;> cases k <;> unfold d paired atEdge <;> simp only [if_pos (Eq.refl _)] <;> split_ifs <;> norm_num
  have baseEdge (t : ℝ) : interpolate (G:=B.G) a d t e = 1/2 := by
    simp [interpolate,a,d,paired,atEdge,fun b k => Ne.symm (away b k)]
  have start : FullStock B.G B.c a := by
    obtain ⟨S,valid,sat,half⟩ := B.half_slack_on_edge dual e oe
    refine ⟨S,valid,sat,fun j => ?_⟩
    by_cases eq : j=e
    · subst j; norm_num [a,atEdge,B.one]; exact half
    · simpa [a,atEdge,eq] using valid.2 j
  have possible := first_tight_pin B.G B.c dual a d an dn (safe _ _ (by norm_num) (by norm_num) (by norm_num)) start
  have stock : FullStock B.G B.c (interpolate (G:=B.G) a d 1) := by
    rcases possible with ok|⟨t,g,tn,lt,dpos,eq,F,valid,sat,caps⟩
    · exact ok
    exfalso
    have noncentral : g ≠ SaturatedCenter.pin B.G := by
      intro cen
      have nul b k : price g (l b k) = 0 := by
        have o := ord b k
        simp [cen,price,SaturatedCenter.pin_ordinary o.1,SaturatedCenter.pin_ordinary o.2,siteDist]
      linarith [zeroCost g nul]
    have gapOne := B.price_gap g noncentral
    have linear := eq
    rw [linear_loss,A] at linear
    have tpos : 0 < t := by
      apply lt_of_le_of_ne tn
      intro et
      have t0 : t=0 := et.symm
      have le := length_le_two g.val e
      change (price g e : ℝ)/2 ≤ 2 at le
      rw [t0,zero_mul,add_zero] at linear
      have pg : price g e = 4 := by exact_mod_cast (show (price g e : ℝ)=4 by linarith)
      have gs : pinnedCost B.c g = terminalCeiling B.G B.c+1 := by rw [pg] at linear; push_cast at linear; linarith
      linarith [zeroCost g (zeros g gs pg)]
    have hpaid : loss B.G (interpolate (G:=B.G) a d t) f = gap f := by
      rw [linear_loss,A,four,zeroCost f (zeros f slack four)]
      unfold gap; rw [slack]; norm_num
    obtain ⟨fg,filled⟩ := saturated_geodesics B.G B.c _ F valid sat caps f hpaid
    have gg := (saturated_geodesics B.G B.c _ F valid sat caps g eq).1
    have pe : 0 < lengthOf f.val e := by change 0 < (price f e : ℝ)/2; rw [four]; norm_num
    have full := filled e pe
    rw [baseEdge,B.one,Nat.cast_one] at full
    have loose b k : load F (l b k) < 1 := by
      have h := caps (l b k)
      rw [B.one,Nat.cast_one] at h
      have inc : 0 < t*d (l b k) := mul_pos tpos (by linarith [dleg b k])
      change _ ≤ _ - (a (l b k) + _) at h
      linarith [an (l b k)]
    obtain ⟨α,β,rel,left,right⟩ := prefixBound F g valid sat (by linarith) loose fg gg
    have sum : (α:ℝ) + (price g e : ℝ) + β = 4 := by exact_mod_cast rel
    have pair (k) : (price g (l false k) : ℝ) + price g (l true k) ≤ (α:ℝ) + β := by
      exact_mod_cast Nat.add_le_add (left k) (right k)
    have ltD := mul_pos (sub_pos.mpr lt) dpos
    have under : pinnedCost B.c g - terminalCeiling B.G B.c < (price g e : ℝ)/4 + loss B.G d g := by nlinarith
    rw [D] at under
    linarith [pair false,pair true]
  let δ := interpolate (G:=B.G) a c' 1
  have cn j : 0 ≤ c' j := by unfold c' paired atEdge; split_ifs <;> norm_num
  have feasible := (full_iff_prices B.G B.c dual (interpolate (G:=B.G) a d 1) (fun j => by simpa [interpolate] using add_nonneg (an j) (dn j))
    (fun j => by simpa only [interpolate,one_mul,d] using safe (15/32) (1/32) (by norm_num) (by norm_num) (by norm_num) j)).mp stock
  have extreme : FullStock B.G B.c δ := by
    apply (full_iff_prices B.G B.c dual δ (fun j => by simpa [δ,interpolate] using add_nonneg (an j) (cn j))
      (fun j => by simpa only [δ,interpolate,one_mul,c'] using safe (1/2) 0 (by norm_num) (by norm_num) (by norm_num) j)).mpr
    intro g
    have mid := feasible g
    rw [linear_loss,A,D] at mid
    change loss _ (interpolate (G:=B.G) a c' 1) g ≤ _
    rw [linear_loss,A,C]
    obtain ⟨h,hg⟩ := pinnedCost_integer_of_euler B.c (fun v hv => by rw [B.normal.2 v hv]; decide) g
    let z := ∑ w, degree B.G B.c (B.G.terminal w)
    have hz : terminalCeiling B.G B.c = (z:ℝ) := by simp [terminalCeiling,z]
    have small k : (price g k : ℝ) ≤ 4 := by
      have le := length_le_two g.val k
      change (price g k : ℝ)/2 ≤ 2 at le
      linarith
    have pos b : 0 ≤ (price g (l b true) : ℝ) := Nat.cast_nonneg _
    rw [hg,hz] at mid ⊢
    apply le_of_not_gt
    intro bad
    have ir : 4*h < price g e + price g (l false false) + price g (l true false) + 4*z := by
      exact_mod_cast (show 4*(h:ℝ) < (price g e : ℝ) + price g (l false false) + price g (l true false) + 4*(z:ℝ) by linarith)
    have plus : 4*(h:ℝ)+1 ≤ (price g e : ℝ) + price g (l false false) + price g (l true false) + 4*(z:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt ir
    linarith [small (l false false),small (l true false),pos false,pos true]
  obtain ⟨F,valid,sat,cap⟩ := extreme
  have half (j) (sv : (1:ℝ)/2 ≤ δ j) : load F j ≤ 1/2 := by
    have h := cap j; rw [B.one,Nat.cast_one] at h; linarith
  refine ⟨F,valid,sat,half _ ?_,half _ ?_,half _ ?_⟩
  all_goals unfold δ interpolate a c' paired atEdge; simp only [if_true,one_mul]; split_ifs <;> norm_num

end
end Multiflow.DoubleClique.Island.PriceFour
