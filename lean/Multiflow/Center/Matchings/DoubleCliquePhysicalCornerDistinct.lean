import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerMeet
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerRestrict

/-! The two failed unit splits nominate different terminal labels on
their common surviving gate. Restoring an equal nomination would give
an original noncentral pin of cost Q+1/4. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open private exterior from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
open private actual_arm from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
variable {n m : ℕ}

/-- Both witnesses come from the two physical unit splits. When their
biased half-shortcut stocks reach the original ceiling, their far-end
same-color nominations are distinct. -/
theorem distinct_nominations (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H) (rho : Pinned B.G) (s t b : Terminal n m)
    (st : dist s t=2) (sb : dist s b=1) (original : pinnedCost B.c rho=terminalCeiling B.G B.c+1)
    (atX : rho.val x=natural s) (atW : rho.val (D.neighbor (0,false))=natural t)
    (atI : rho.val (D.neighbor (0,true))=natural s) (atJ : rho.val (D.neighbor (1,true))=natural s)
    (arm : D.neighbor (1,false)=B.G.terminal b) (ord : CutParity.Ordinary B.G (D.neighbor (0,false)))
    (F H : Stock (network D)) (nnF : ∀ z∈F, 0≤z.2) (nnH : ∀ z∈H, 0≤z.2)
    (capF : ∀ j, load F j ≤ biased D (1/2) j) (capH : ∀ j, load H j ≤ otherBias D (1/2) j)
    (topF : terminalCeiling B.G B.c ≤ value F) (topH : terminalCeiling B.G B.c ≤ value H) :
    ∃ (f : Pinned D.network) (g : Pinned (alternate D).network) (ξ η : Terminal n m),
      f ∈ minimizers D.network D.capacity ∧ g ∈ minimizers (alternate D).network (alternate D).capacity ∧
      ξ ≠ η ∧ dist b ξ=2 ∧ dist b η=2 ∧
      f.val (port D 0 false)=natural ξ ∧ f.val (port D 0 true)=natural ξ ∧ f.val (port D 1 true)=natural b ∧
      g.val (port D 0 false)=natural η ∧ g.val (port D 1 true)=natural η ∧ g.val (port D 0 true)=natural b ∧
      value F=price D f (biased D (1/2)) ∧ value H=price D g (otherBias D (1/2)) := by
  let Q := terminalCeiling B.G B.c
  let o := corner_restriction D rho
  obtain ⟨f,g,ξ,η,mf,mg,bx,byy,fw,fi,fj,gw,gj,gi,_,_,fx,gy,_,_,_,_⟩ :=
    two_biases B D dual arm (le_refl (1/2 : ℝ)) F H nnF nnH capF capH topF topH
  refine ⟨f,g,ξ,η,mf,mg,?_,bx,byy,fw,fi,fj,gw,gj,gi,fx,gy⟩
  rintro rfl
  obtain ⟨ot,ou⟩ := restricted_half_corners D rho Q s t b original atX atW atI atJ arm st sb
  have admiss (u : Pinned D.network) := pinned_admissible (G := network D) u.val u.property
  have low (u : Pinned D.network) : Q ≤ price D u (biased D (1/2)) :=
    topF.trans (realWeakDuality _ (admiss u) F nnF _ capF)
  have high (u : Pinned D.network) : Q ≤ price D u (otherBias D (1/2)) :=
    topH.trans (realWeakDuality _ (admiss u) H nnH _ capH)
  have fQ : price D f (biased D (1/2))=Q := (low f).antisymm' (by
    rw [← fx]; exact (realWeakDuality _ (admiss o) F nnF _ capF).trans ot.le)
  have gQ : price D g (otherBias D (1/2))=Q := (high g).antisymm' (by
    rw [← gy]; exact (realWeakDuality _ (admiss o) H nnH _ capH).trans ou.le)
  obtain ⟨k,wc,ic,jc,bc,bill⟩ := common_nomination D o f g Q s t b ξ st sb bx
    ((restricted_port D rho _ _).trans atW) ((restricted_port D rho _ _).trans atI)
    ((restricted_port D rho _ _).trans atJ) (actual_arm D arm o)
    fw fi fj (actual_arm D arm f) gw gi gj (actual_arm D arm g) low high ot ou fQ gQ
  let h := D.asRows.replacement k .center
  have farW : h.val (D.neighbor (0,false))=k.val (port D 0 false) := D.asRows.replacement_off k .center _ (D.away _)
  have ne : h ≠ SaturatedCenter.pin B.G := by
    intro same
    have atW' := (congrArg (fun z : Pinned B.G => z.val (D.neighbor (0,false))) same).trans (SaturatedCenter.pin_ordinary ord)
    rw [← farW,atW'] at wc
    contradiction
  have star : (∑ j : FourPorts, (siteDist .center (k.val (port D j.1 j.2)) : ℝ))=3 := by
    have ttl : siteDist (.center : Site n m) (natural b)=2 := by cases b <;> rfl
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,Fintype.sum_bool,ic,jc,bc,wc,ttl]
    norm_num [siteDist]
  have restore := price_restore D k .center
  rw [star] at restore
  have loss := B.price_gap h ne
  change Q + 1 ≤ pinnedCost B.c h at loss
  change pinnedCost B.c h = _ at restore
  linarith only [loss,restore,bill]

end
end Multiflow.DoubleClique.Island.PhysicalCorner
