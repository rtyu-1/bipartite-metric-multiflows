import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! Two centered corner blockers which nominate the same true terminal
meet at a noncentral midpoint on the surviving far end. The cost of
this meet on the midpoint of the two biased capacities determines exactly
how much exterior price remains after the star is restored. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open private exterior from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem mid_geometry (s t b q : Terminal n m) (ts : dist s t = 2)
    (sb : dist s b = 1) (bq : dist b q = 2) :
    let W := SitePrice.meet (natural t) (natural q)
    let U := SitePrice.meet (natural s) (natural q)
    let V := SitePrice.meet (natural s) (natural b)
    siteDist W U=2 ∧ siteDist W V=2 ∧ SitePrice.meet U V=.center ∧
    SitePrice.meet V U=.center ∧ siteDist .center W=1 ∧ siteDist .center (natural b)=2 := by
  cases s <;> cases t <;> cases b <;> cases q <;>
    simp only [dist] at ts sb bq <;> try (split_ifs at ts sb bq) <;> try contradiction
  all_goals simp_all [SitePrice.meet,natural,siteDist,leftPrice,rightPrice]
  all_goals aesop

private theorem cap_pos (D : FourFork G c v) {a b q r : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hq : 0≤q) (hr : 0≤r) (e) : 0 ≤ capacity D a b q r e := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) e
  · refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
    · simp [capacity]
    · simp only [capacity,Fin.addCases_left,Fin.addCases_right]; split <;> assumption
  · simp only [capacity,Fin.addCases_right]; split <;> assumption

private def midpointCap (D : FourFork G c v) := capacity D (1/4) (1/2) (1/4) (1/2)

private theorem midpoint_price (D : FourFork G c v) (f : Pinned D.network) :
    2 * price D f (midpointCap D) = price D f (biased D (1/2)) + price D f (otherBias D (1/2)) := by
  unfold midpointCap biased otherBias
  rw [price_account,price_account,price_account]
  ring

private theorem same_price (D : FourFork G c v) (f : Pinned D.network) (eq : fee D f 0 0 = fee D f 0 1) :
    price D f (biased D (1/2)) = price D f (otherBias D (1/2)) := by
  unfold biased otherBias
  rw [price_account,price_account,eq]
  ring

private theorem meet_price (D : FourFork G c v) (cap : Fin (network D).nE → ℝ) (nonneg : ∀ j, 0≤cap j)
    (f g : Pinned D.network) (Q : ℝ) (low : ∀ h : Pinned D.network, Q≤price D h cap)
    (ft : price D f cap=Q) (gt : price D g cap=Q) :
    price D (SitePrice.pinMeet f g) cap=Q :=
  (SitePrice.tight_uncross (G := network D) cap nonneg f g Q low ft gt).1

/-- Equality of the two nominated roots produces a surviving physical pin.
Its far vertex is one step from the center, both ordinary ports are
central, and its external cost is Q − 5/4. -/
theorem common_nomination (D : FourFork G c v) (o f g : Pinned D.network) (Q : ℝ)
    (s t b q : Terminal n m)
    (st : dist s t=2) (sb : dist s b=1) (bq : dist b q=2)
    (ow : o.val (port D 0 false)=natural t) (oi : o.val (port D 0 true)=natural s)
    (oj : o.val (port D 1 true)=natural s) (ob : o.val (port D 1 false)=natural b)
    (fw : f.val (port D 0 false)=natural q) (fi : f.val (port D 0 true)=natural q)
    (fj : f.val (port D 1 true)=natural b) (fb : f.val (port D 1 false)=natural b)
    (gw : g.val (port D 0 false)=natural q) (gi : g.val (port D 0 true)=natural b)
    (gj : g.val (port D 1 true)=natural q) (gb : g.val (port D 1 false)=natural b)
    (lo : ∀ h : Pinned D.network, Q≤price D h (biased D (1/2)))
    (hi : ∀ h : Pinned D.network, Q≤price D h (otherBias D (1/2)))
    (tx : price D o (biased D (1/2))=Q) (ty : price D o (otherBias D (1/2))=Q)
    (fx : price D f (biased D (1/2))=Q) (gy : price D g (otherBias D (1/2))=Q) :
    ∃ k : Pinned D.network, siteDist .center (k.val (port D 0 false))=1 ∧
      k.val (port D 0 true)=.center ∧ k.val (port D 1 true)=.center ∧
      k.val (port D 1 false)=natural b ∧ exterior D k + 5/4 = Q := by
  obtain ⟨a0,a1,lr,rl,step,bb⟩ := mid_geometry s t b q st sb bq
  let L := SitePrice.pinMeet o f
  let R := SitePrice.pinMeet o g
  let k := SitePrice.pinMeet L R
  have lx : price D L (biased D (1/2))=Q := meet_price D _ (cap_pos D (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) o f Q lo tx fx
  have ry : price D R (otherBias D (1/2))=Q := meet_price D _ (cap_pos D (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) o g Q hi ty gy
  have lp : fee D L 0 0 = fee D L 0 1 := by
    simp only [L,fee,SitePrice.pinMeet,SitePrice.combine,ow,oi,oj,fw,fi,fj]
    exact a0.trans a1.symm
  have rp : fee D R 0 0 = fee D R 0 1 := by
    simp only [R,fee,SitePrice.pinMeet,SitePrice.combine,ow,oi,oj,gw,gi,gj]
    exact a1.trans a0.symm
  have pay : price D k (midpointCap D)=Q := by
    apply meet_price D (midpointCap D) (cap_pos D (by norm_num) (by norm_num) (by norm_num) (by norm_num)) L R Q
    · intro h; linarith [midpoint_price D h,lo h,hi h]
    · linarith [midpoint_price D L,same_price D L lp]
    · linarith [midpoint_price D R,same_price D R rp]
  have kw : k.val (port D 0 false)=SitePrice.meet (natural t) (natural q) := by
    simp only [k,L,R,SitePrice.pinMeet,SitePrice.combine,ow,fw,gw,SitePrice.meet_self]
  have ki : k.val (port D 0 true)=.center := by
    simpa only [k,L,R,SitePrice.pinMeet,SitePrice.combine,oi,fi,gi] using lr
  have kj : k.val (port D 1 true)=.center := by
    simpa only [k,L,R,SitePrice.pinMeet,SitePrice.combine,oj,fj,gj] using rl
  have kb : k.val (port D 1 false)=natural b := by
    simp only [k,L,R,SitePrice.pinMeet,SitePrice.combine,ob,fb,gb,SitePrice.meet_self]
  have wc : siteDist .center (k.val (port D 0 false))=1 := kw ▸ step
  refine ⟨k,wc,ki,kj,kb,?_⟩
  rw [midpointCap,price_account] at pay
  simp only [fee,ki,kj,kb,siteDist_symm _ .center,wc,bb,Nat.cast_one,Nat.cast_ofNat] at pay
  linarith

end
end Multiflow.DoubleClique.Island.PhysicalCorner
