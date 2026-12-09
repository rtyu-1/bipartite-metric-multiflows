import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerMeet
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerRestrict

/-! A price-three natural endpoint with a single opposite-bank arm cannot
support the one-third biased corner. The centered pin would have one or
two units of doubled shortcut price at weight 1/3, with an integral
doubled exterior price. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open private exterior old_price from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
open private actual_arm from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
open private cap_pos meet_price from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerMeet
open private restrictPin from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice
open private costTwice twice_eq from Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
variable {n m : ℕ}

private theorem third_geometry (s b q : Terminal n m) (y : Site n m)
    (sb : dist s b=1) (bq : dist b q=2) (three : siteDist (natural s) y=3) :
    let U := SitePrice.meet (natural s) (natural q)
    let V := SitePrice.meet (natural s) (natural b)
    let W := SitePrice.meet y (natural q)
    (siteDist W U=1 ∨ siteDist W U=2) ∧ siteDist (natural b) U=3 ∧ siteDist (natural b) V=1 := by
  cases s <;> cases b <;> cases q <;> cases y <;>
    simp only [dist,natural,siteDist,leftPrice,rightPrice] at sb bq three <;>
    try (split_ifs at sb bq three) <;> try contradiction
  all_goals simp only [natural,SitePrice.meet,siteDist,leftPrice,rightPrice]
  all_goals try (split_ifs) <;> simp_all
  all_goals right; exact Ne.symm (by assumption)

theorem no_third_corner (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (rho : Pinned B.G) (s b : Terminal n m)
    (slack : pinnedCost B.c rho=terminalCeiling B.G B.c+1) (atX : rho.val x=natural s)
    (three : PriceFour.price rho (D.arm (0,false))=3) (sb : dist s b=1)
    (atI : rho.val (D.neighbor (0,true))=natural s) (atJ : rho.val (D.neighbor (1,true))=natural s)
    (arm : D.neighbor (1,false)=B.G.terminal b)
    (F : Stock (network D)) (nn : ∀ z∈F, 0≤z.2) (cap : ∀ j, load F j ≤ biased D (1/3) j)
    (top : terminalCeiling B.G B.c ≤ value F) : False := by
  let Q := terminalCeiling B.G B.c
  let o := corner_restriction D rho
  let w := rho.val (D.neighbor (0,false))
  have ow : o.val (port D 0 false)=w := restricted_port D rho _ _
  have oi : o.val (port D 0 true)=natural s := (restricted_port D rho 0 true).trans atI
  have oj : o.val (port D 1 true)=natural s := (restricted_port D rho 1 true).trans atJ
  have ob := actual_arm D arm o
  have sw : siteDist (natural s) w=3 := by
    rcases D.joined (0,false) with j|j
    · simpa only [PriceFour.price,j,Prod.fst,Prod.snd,atX,w] using three
    · simpa only [PriceFour.price,j,Prod.fst,Prod.snd,atX,w,siteDist_symm _ (natural s)] using three
  have ext : D.asRows.replacement o (natural s)=rho := by
    apply Subtype.ext; funext z
    by_cases eq : z=x
    · subst z; exact (D.asRows.replacement_at ..).trans atX.symm
    · rw [D.asRows.replacement_off _ _ _ eq]
      simp [o,corner_restriction,restrictPin]
  have sum : (∑ i : FourPorts, (siteDist (natural s) (o.val (port D i.1 i.2)) : ℝ))=5 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,Fintype.sum_bool,ow,oi,oj,ob,sw,natural_distance,sb]
    cases s <;> norm_num [dist]
  have rest := price_restore D o (natural s)
  rw [ext,slack,sum] at rest
  obtain ⟨f,q,_,bq,fw,fi,fj,_,ft,_⟩ := CenterCase.physical_biased_corner B D dual b arm (by norm_num : (1/3 : ℝ)≤1/2) F nn cap top
  have ow3 : fee D o 0 0=3 := by rw [fee,ow,oi,siteDist_symm]; exact sw
  have b2 : siteDist (natural b) (natural s)=2 := by rw [siteDist_symm,natural_distance,sb]
  have ob1 : fee D o 1 1=2 := by rw [fee,ob,oj]; exact b2
  have ob0 : fee D o 1 0=2 := by rw [fee,ob,oi]; exact b2
  have ot : price D o (biased D (1/3))=Q := by
    rw [biased,price_account,ow3,ob1,ob0]
    dsimp only [Q]
    linarith only [rest]
  have low (k : Pinned D.network) : Q≤price D k (biased D (1/3)) :=
    top.trans (realWeakDuality _ (pinned_admissible (G := network D) k.val k.property) F nn _ cap)
  have sumF : value F=Q := top.antisymm' ((realWeakDuality _ (pinned_admissible (G := network D) o.val o.property) F nn _ cap).trans ot.le)
  let L := SitePrice.pinMeet o f
  have lp : price D L (biased D (1/3))=Q := meet_price D _ (cap_pos D (by norm_num) (by norm_num) (by norm_num) (by norm_num)) o f Q low ot (ft.symm.trans sumF)
  obtain ⟨oneTwo,wrong,right⟩ := third_geometry s b q w sb bq sw
  have wg : L.val (port D 0 false)=SitePrice.meet w (natural q) := congrArg₂ SitePrice.meet ow fw
  have il : L.val (port D 0 true)=SitePrice.meet (natural s) (natural q) := congrArg₂ SitePrice.meet oi fi
  have jl : L.val (port D 1 true)=SitePrice.meet (natural s) (natural b) := congrArg₂ SitePrice.meet oj fj
  have blame : L.val (port D 1 false)=natural b := actual_arm D arm L
  have a : fee D L 0 0=1 ∨ fee D L 0 0=2 := by simpa only [fee,wg,il] using oneTwo
  have b3 : fee D L 1 0=3 := by simpa only [fee,blame,il] using wrong
  have b1 : fee D L 1 1=1 := by simpa only [fee,blame,jl] using right
  let T := costTwice D.network D.capacity L
  let S := ∑ t, degree B.G B.c (B.G.terminal t)
  have sq : (S : ℝ)=Q := by simp [S,Q,terminalCeiling]
  have tt : (T : ℝ) = 2*pinnedCost D.capacity L := twice_eq L
  rw [old_price,b1] at tt
  rw [biased,price_account,b1,b3] at lp
  rcases a with a|a <;> rw [a] at tt lp
  · have scale : 3*(T : ℝ)+1=6*(S : ℝ) := by linarith only [sq,tt,lp]
    have nat : 3*T+1=6*S := by exact_mod_cast scale
    omega
  · have scale : 3*(T : ℝ)=6*(S : ℝ)+1 := by linarith only [sq,tt,lp]
    have nat : 3*T=6*S+1 := by exact_mod_cast scale
    omega

end
end Multiflow.DoubleClique.Island.PhysicalCorner
