import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerDistinct
import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalCornerRecovery

/-! The two different endpoint nominations follow directly from an
original slack-one pin. Both indexed corner stocks and both minimizing
pins are constructed from that original pin. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
variable {n m : ℕ}

theorem original_distinct_nominations (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (rho : Pinned B.G)
    (slack : pinnedCost B.c rho=terminalCeiling B.G B.c+1)
    (four : PriceFour.price rho (D.arm (0,false))=4)
    (ord : CutParity.Ordinary B.G (D.neighbor (0,false))) (b : Terminal n m)
    (arm : D.neighbor (1,false)=B.G.terminal b) :
    ∃ (F H : Stock (network D)) (f : Pinned D.network) (g : Pinned (alternate D).network) (ξ η : Terminal n m),
      f ∈ minimizers D.network D.capacity ∧ g ∈ minimizers (alternate D).network (alternate D).capacity ∧
      ξ ≠ η ∧ dist b ξ=2 ∧ dist b η=2 ∧
      f.val (port D 0 false)=natural ξ ∧ f.val (port D 0 true)=natural ξ ∧ f.val (port D 1 true)=natural b ∧
      g.val (port D 0 false)=natural η ∧ g.val (port D 1 true)=natural η ∧ g.val (port D 0 true)=natural b ∧
      (∀ z∈F, 0≤z.2) ∧ (∀ z∈H, 0≤z.2) ∧
      (∀ j, load F j ≤ biased D (1/2) j) ∧ (∀ j, load H j ≤ otherBias D (1/2) j) ∧
      value F=terminalCeiling B.G B.c ∧ value H=terminalCeiling B.G B.c ∧
      value F=price D f (biased D (1/2)) ∧ value H=price D g (otherBias D (1/2)) := by
  obtain ⟨s,t,u,h,ax,aw,st,hu,su,_,rest,zeros⟩ := PriceFour.original_gate B dual D rho slack (0,false) four ord
  have hh : (1,false)=h := by by_contra ne; exact rest _ ne b arm
  have ub : u=b := B.G.terminal_injective (hu.symm.trans (hh ▸ arm))
  subst u
  have ai := (zeros (0,true) (by rw [← hh]; decide) (by decide)).2
  have aj := (zeros (1,true) (by rw [← hh]; decide) (by decide)).2
  obtain ⟨F,H,fnn,hnn,fc,hc,ft,ht⟩ := original_bias_stocks B dual D rho slack four ord b arm
  obtain ⟨f,g,ξ,η,mf,mg,ne,bx,byy,fw,fi,fj,gw,gj,gi,fx,gy⟩ :=
    distinct_nominations B D dual rho s t b st su slack ax aw ai aj arm ord F H fnn hnn fc hc ft ht
  let o := corner_restriction D rho
  obtain ⟨ofee,ohfee⟩ := restricted_half_corners D rho _ s t b slack ax aw ai aj arm st su
  have adm := pinned_admissible (G := network D) o.val o.property
  have fbound := realWeakDuality _ adm F fnn _ fc
  have hbound := realWeakDuality _ adm H hnn _ hc
  exact ⟨F,H,f,g,ξ,η,mf,mg,ne,bx,byy,fw,fi,fj,gw,gj,gi,fnn,hnn,fc,hc,
    ft.antisymm' (fbound.trans ofee.le),ht.antisymm' (hbound.trans ohfee.le),fx,gy⟩

end
end Multiflow.DoubleClique.Island.PhysicalCorner
