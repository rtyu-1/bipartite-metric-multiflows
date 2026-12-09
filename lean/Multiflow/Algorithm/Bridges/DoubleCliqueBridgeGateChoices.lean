import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing

/-! A noncenter label cannot be tight at both ends of an ordinary
bridge. At an independently unrounded shore no color can have two
distinct tight natural labels. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private pasted edge_account from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
variable {n m : ℕ} (B : UniqueCenterFailure n m)

def GateTight (e : Fin B.G.nE) (x : Fin B.G.nV) (z : Site n m) : Prop :=
  ∃ f : Pinned B.G, f.val x=z ∧
    pinnedCost (fun j => if j=e then 0 else B.c j) f=terminalCeiling B.G B.c

theorem UniqueCenterFailure.bridge_pin_disjoint (dual : PinnedDuality B.G) (e : Fin B.G.nE)
    (v w : Fin B.G.nV) (join : B.G.Joins e v w) (ov : CutParity.Ordinary B.G v)
    (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (z : Site n m) (nz : z ≠ .center) (lv : GateTight B e v z) (rw : GateTight B e w z) : False := by
  classical
  obtain ⟨f,fv,fp⟩ := lv
  obtain ⟨g,gw,gp⟩ := rw
  let c (j : Fin B.G.nE) := if j=e then 0 else B.c j
  let bank := shoreCapacity B.G B.c e side
  have oe : IsOrdinaryEdge B.G e := by
    rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨ov,ow⟩
    · exact ⟨ow,ov⟩
  have ce : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by
    rcases join with h|h
    · simpa [h] using sep
    · simpa [h] using sep.symm
  obtain ⟨F,feas,sat,empty⟩ := B.empty_bridge dual e oe side ce closed
  have valid : Feasible B.G c F := by
    refine ⟨feas.1,fun j => ?_⟩
    by_cases hit : j=e
    · subst j
      simp [c,empty]
    · simpa [c,hit] using feas.2 j
  have top := (ceiling_iff_saturated feas).mpr sat
  have lower (h : Pinned B.G) : terminalCeiling B.G B.c ≤ pinnedCost c h :=
    top.symm.le.trans (weakDuality (pinned_admissible h.val h.property) valid)
  have cost (a b : Pinned B.G) :
      pinnedCost (bank false) a+pinnedCost (bank true) b=pinnedCost c (pasted side a b) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (edge_account B e side closed a b j).2)
  have self (a : Pinned B.G) : pasted side a a = a := by
    apply Subtype.ext
    funext j
    simp [pasted]
  have ca := cost f f
  have cb := cost g g
  rw [self,fp] at ca
  rw [self,gp] at cb
  have mix (a b : Pinned B.G) (av : (pasted side a b).val v=z) (bw : (pasted side a b).val w=z)
      (price : pinnedCost c (pasted side a b)=terminalCeiling B.G B.c) : False := by
    let h := pasted side a b
    have zero : lengthOf h.val e=0 := by
      rw [LeafMetric.arm_price join h,av,bw,(siteDist_eq_zero _ _).mpr rfl]
      norm_num
    have equal : pinnedCost B.c h=pinnedCost c h := by
      unfold pinnedCost dualCost
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=e
      · subst j
        simp [c,zero]
      · simp [c,hj]
    have diff : h ≠ SaturatedCenter.pin B.G := by
      intro same
      apply nz
      exact av.symm.trans ((congrArg (fun a : Pinned B.G => a.val v) same).trans (SaturatedCenter.pin_ordinary ov))
    have gap := B.price_gap h diff
    change pinnedCost c h=_ at price
    linarith
  have ab := cost f g
  have ba := cost g f
  have pa : pinnedCost c (pasted side f g)=terminalCeiling B.G B.c := by
    linarith [lower (pasted side f g),lower (pasted side g f)]
  have pb : pinnedCost c (pasted side g f)=terminalCeiling B.G B.c := by
    linarith [lower (pasted side f g),lower (pasted side g f)]
  cases hv : side v <;> cases hw : side w
  · exact (sep (hv.trans hw.symm)).elim
  · exact mix f g (by simp [pasted,hv,fv]) (by simp [pasted,hw,gw]) pa
  · exact mix g f (by simp [pasted,hv,fv]) (by simp [pasted,hw,gw]) pb
  · exact (sep (hv.trans hw.symm)).elim

theorem UniqueCenterFailure.bridge_sparse_shore (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (dual : PinnedDuality B.G) (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) :
    ∃ x ∈ ({v,w} : Finset (Fin B.G.nV)), ¬ GridOpt B.G (shoreCapacity B.G B.c e side (side x)) 2 ∧
      ∀ s t : Terminal n m, GateTight B e x (natural s) → GateTight B e x (natural t) → dist s t ≠ 2 := by
  have sparse (v w : Fin B.G.nV) (edge : B.G.Joins e v w) (a : CutParity.Ordinary B.G v)
      (b : CutParity.Ordinary B.G w) (diff : side v ≠ side w)
      (bad : ¬ GridOpt B.G (shoreCapacity B.G B.c e side (side w)) 2)
      (s t : Terminal n m) (hs : GateTight B e w (natural s)) (ht : GateTight B e w (natural t)) :
      dist s t ≠ 2 := by
    rintro far
    obtain ⟨f,fv,fp⟩ := hs
    obtain ⟨g,gw,gp⟩ := ht
    exact bad (B.bridge_shore_grid red blue dual e v w edge a b side diff closed s t far f g fv gw fp gp)
  by_cases ua : GridOpt B.G (shoreCapacity B.G B.c e side (side v)) 2
  · have bad : ¬ GridOpt B.G (shoreCapacity B.G B.c e side (side w)) 2 := by
      intro ub
      have oe : IsOrdinaryEdge B.G e := by
        rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
        · exact ⟨ov,ow⟩
        · exact ⟨ow,ov⟩
      have ce : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by
        rcases join with h|h
        · simpa [h] using sep
        · simpa [h] using sep.symm
      apply B.not_both_bridge_grids dual e oe side ce closed
      intro k
      cases hv : side v <;> cases hw : side w <;> cases k <;> simp_all
    exact ⟨w,by simp,bad,sparse v w join ov ow sep bad⟩
  · exact ⟨v,by simp,ua,sparse w v join.symm ow ov sep.symm ua⟩

end
end Multiflow.DoubleClique.Island
