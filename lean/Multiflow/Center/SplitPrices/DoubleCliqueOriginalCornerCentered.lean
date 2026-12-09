import Multiflow.Center.SplitPrices.DoubleCliqueOriginalCornerNominations

/-! The two distinct nominations hold simultaneously as explicit
midpoint labels of tight pins on one four-shortcut capacity vector. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open private actual_arm from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
open private mid_geometry cap_pos midpoint_price same_price meet_price midpointCap from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerMeet
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {x : Fin G.nV}

/-- Both pins price the same four physically indexed shortcut records.
The Boolean distinguishes the preferred ordinary socket, indexed 0 or 1. -/
structure Nominations (D : FourFork G c x) (Q : ℝ) (s t b : Terminal n m) where
  label : Bool → Terminal n m
  different : label false ≠ label true
  far : ∀ j, dist b (label j)=2
  pin : Bool → Pinned D.network
  tight : ∀ j, price D (pin j) (capacity D (1/4) (1/2) (1/4) (1/2))=Q
  gate : ∀ j, (pin j).val (port D 0 false)=SitePrice.meet (natural t) (natural (label j))
  first : (pin false).val (port D 0 true)=SitePrice.meet (natural s) (natural (label false))
  second : (pin true).val (port D 1 true)=SitePrice.meet (natural s) (natural (label true))

theorem original_centered_nominations (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (rho : Pinned B.G)
    (slack : pinnedCost B.c rho=terminalCeiling B.G B.c+1)
    (four : PriceFour.price rho (D.arm (0,false))=4)
    (ord : CutParity.Ordinary B.G (D.neighbor (0,false))) (b : Terminal n m)
    (arm : D.neighbor (1,false)=B.G.terminal b) :
    ∃ s t : Terminal n m, rho.val x=natural s ∧ rho.val (D.neighbor (0,false))=natural t ∧
      dist s t=2 ∧ dist s b=1 ∧ Nonempty (Nominations D (terminalCeiling B.G B.c) s t b) := by
  let Q := terminalCeiling B.G B.c
  obtain ⟨s,t,u,h,ax,aw,st,hu,su,_,rest,zeros⟩ := PriceFour.original_gate B dual D rho slack (0,false) four ord
  have hh : (1,false)=h := by by_contra ne; exact rest _ ne b arm
  have ub : u=b := B.G.terminal_injective (hu.symm.trans (hh ▸ arm))
  subst u
  have ai := (zeros (0,true) (by rw [← hh]; decide) (by decide)).2
  have aj := (zeros (1,true) (by rw [← hh]; decide) (by decide)).2
  obtain ⟨F,H,f,g,ξ,η,_,_,ne,bx,byy,fw,fi,fj,gw,gj,gi,fnn,hnn,fc,hc,ft,ht,fx,gy⟩ :=
    original_distinct_nominations B dual D rho slack four ord b arm
  let o := corner_restriction D rho
  let L := SitePrice.pinMeet o f
  let R := SitePrice.pinMeet o g
  have admiss (u : Pinned D.network) := pinned_admissible (G := network D) u.val u.property
  have low (u : Pinned D.network) : Q ≤ price D u (biased D (1/2)) :=
    ft.symm.le.trans (realWeakDuality _ (admiss u) F fnn _ fc)
  have high (u : Pinned D.network) : Q ≤ price D u (otherBias D (1/2)) :=
    ht.symm.le.trans (realWeakDuality _ (admiss u) H hnn _ hc)
  obtain ⟨ot,ou⟩ := restricted_half_corners D rho Q s t b slack ax aw ai aj arm st su
  have lx : price D L (biased D (1/2))=Q := meet_price D _ (cap_pos D (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) o f Q low ot (fx.symm.trans ft)
  have ry : price D R (otherBias D (1/2))=Q := meet_price D _ (cap_pos D (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) o g Q high ou (gy.symm.trans ht)
  have ow := (restricted_port D rho 0 false).trans aw
  have oi := (restricted_port D rho 0 true).trans ai
  have oj := (restricted_port D rho 1 true).trans aj
  have wg : L.val (port D 0 false)=SitePrice.meet (natural t) (natural ξ) := congrArg₂ SitePrice.meet ow fw
  have wh : R.val (port D 0 false)=SitePrice.meet (natural t) (natural η) := congrArg₂ SitePrice.meet ow gw
  have il : L.val (port D 0 true)=SitePrice.meet (natural s) (natural ξ) := congrArg₂ SitePrice.meet oi fi
  have jl : L.val (port D 1 true)=SitePrice.meet (natural s) (natural b) := congrArg₂ SitePrice.meet oj fj
  have ir : R.val (port D 0 true)=SitePrice.meet (natural s) (natural b) := congrArg₂ SitePrice.meet oi gi
  have jr : R.val (port D 1 true)=SitePrice.meet (natural s) (natural η) := congrArg₂ SitePrice.meet oj gj
  obtain ⟨a1,a2,_⟩ := mid_geometry s t b ξ st su bx
  obtain ⟨b1,b2,_⟩ := mid_geometry s t b η st su byy
  have lp : fee D L 0 0 = fee D L 0 1 := by simp only [fee,wg,il,jl]; exact a1.trans a2.symm
  have rp : fee D R 0 0 = fee D R 0 1 := by simp only [fee,wh,ir,jr]; exact b2.trans b1.symm
  refine ⟨s,t,ax,aw,st,su,⟨⟨fun j => if j then η else ξ,ne,?_,fun j => if j then R else L,?_,?_,il,jr⟩⟩⟩
  · intro j
    cases j <;> assumption
  · intro j
    cases j
    · change price D L (midpointCap D)=Q
      linarith only [lx,midpoint_price D L,same_price D L lp]
    · change price D R (midpointCap D)=Q
      linarith only [ry,midpoint_price D R,same_price D R rp]
  · intro j
    cases j <;> assumption

end
end Multiflow.DoubleClique.Island.PhysicalCorner
