import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialShave

/-! The terminal arm paired against a one-third ordinary leg cannot
lead to another root of the same class, even at this low load. A
one-fifth shave on its ordinary partner makes the paired deficit strict. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric CenterSplit.Rooted PriceFour
open private d_symm d_nonneg d_le d_triangle from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private high fee signed_route from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourOpposite
open private align from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private ordinary_arm from Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
open private shave_partner from Multiflow.Center.SplitPrices.DoubleCliquePriceThreeUnownedSides
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {x : Fin B.G.nV}

private theorem paired_fee (p u v : Site n m) (A C q : ℝ) (nc : 0≤C) (hc : C≤1)
    (hq : 0≤q) (gap : C-A≤q) :
    (d p u-4)*A+(4-d p v)*C ≤ d u v + 4*q := by
  have tri := d_triangle p v u
  rw [d_symm v u] at tri
  have one := mul_le_mul_of_nonneg_right tri nc
  have two := mul_le_mul_of_nonneg_left hc (d_nonneg u v)
  have three := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr (d_le p u))
  nlinarith only [one,two,three,mul_nonneg (d_nonneg p u) hq]

private theorem strict_split (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (f : Pinned B.G) (s : Terminal n m) (root : f.val x=natural s)
    (fi : 3≤price f ((ports D).edge 0)) (fh : 3≤price f ((ports D).edge 2))
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (lo : load F ((ports D).edge 0)=1/3) (sh : load F ((ports D).edge 1) ≤ 4/5)
    (full : load F ((ports D).edge 2)=1) : False := by
  let P := ports D
  let σ := Equiv.refl FourPorts
  obtain ⟨p,_,_,_,pr,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  let L := atPorts D g
  have paid (k : Fin 4) (h : high k=true) : 3≤siteDist (f.val x) (f.val (P.neighbor k)) := by
    have hit : 3 ≤ price f (P.edge k) := by fin_cases k <;> first | exact fi | exact fh | contradiction
    exact (price_arm D f (slot k)) ▸ hit
  let K k := fee (natural s) (L k) (high k)
  have sum := charge_four_legs D g K F valid (fun z mem pos => signed_route D B.one f g s root paid z.1 (geo z mem pos))
  have cost := shortcut_total D p
  change outsideCharge D g+d (L 0) (L 1)+d (L 2) (L 3)=_ at cost
  rw [(ceiling_iff_saturated valid).mpr sat,Fin.sum_univ_four] at sum
  change 2*terminalCeiling B.G B.c ≤ outsideCharge D g +
    ((d (natural s) (L 0)-4)*load F (P.edge 0)+(4-d (natural s) (L 1))*load F (P.edge 1)+
      (d (natural s) (L 2)-4)*load F (P.edge 2)+(4-d (natural s) (L 3))*load F (P.edge 3)) at sum
  have lower (k : Fin 4) : 0≤load F (P.edge k) := by
    unfold load
    apply List.sum_nonneg
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    split <;> first | exact valid.1 z hz | exact le_rfl
  have upper (k : Fin 4) : load F (P.edge k)≤1 := by simpa [B.one] using valid.2 (P.edge k)
  have low : load F (P.edge 1)-load F (P.edge 0)≤7/15 := by
    change load F (P.edge 0)=1/3 at lo
    change load F (P.edge 1)≤4/5 at sh
    linarith only [lo,sh]
  have highGap : load F (P.edge 3)-load F (P.edge 2)≤0 := by
    change load F (P.edge 2)=1 at full
    linarith only [full,upper 3]
  have a := paired_fee (natural s) (L 0) (L 1) _ _ (7/15) (lower 1) (upper 1) (by norm_num) low
  have b := paired_fee (natural s) (L 2) (L 3) _ _ 0 (lower 3) (upper 3) le_rfl highGap
  linarith only [a,b,sum,cost,pr,loss]

/-- At an unowned natural end of a price-three edge every actual arm
goes to the opposite class, regardless of the other ordinary prices. -/
theorem unowned_arm_opposite (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i : FourPorts) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t : Terminal n m} (pair : RootPair (f.val x) (f.val (D.neighbor i)) s t)
    (oi : CutParity.Ordinary B.G (D.neighbor i)) (absent : ¬∃ e, B.G.Joins e x (B.G.terminal s))
    (h : FourPorts) (r : Terminal n m) (arm : D.neighbor h=B.G.terminal r) : dist s r=1 := by
  have sr : s≠r := by rintro rfl; exact absent ⟨D.arm h,arm ▸ D.joined h⟩
  have notTwo : dist s r≠2 := by
    intro same
    obtain ⟨a,b,ai,_,_,props⟩ := unowned_sides dual D i f slack pair oi absent
    obtain ⟨oa,zero⟩ := props a (by simp)
    have hi : h≠i := by rintro rfl; exact oi r arm
    have ha : h≠a := by rintro rfl; exact oa r arm
    have three := (price_arm D f i).trans pair.price_three
    have four : price f (D.arm h)=4 := by rw [price_arm,pair.natural_end,arm,f.property,natural_distance,same]
    obtain ⟨F,valid,sat,third,shaved,geo⟩ := shave_partner dual (D.arm i) (D.arm a) (D.arm.injective.ne ai)
      (ordinary_arm B D i oi) (ordinary_arm B D a oa) f slack three zero
    have full : load F (D.arm h)=1 := by
      have link : B.G.Joins (D.arm h) x (B.G.terminal r) := arm ▸ D.joined h
      simpa [B.one] using incident_full_of_terminalLoad valid r (sat.1 r) (D.arm h)
        (by rcases link with eq|eq <;> simp [eq])
    obtain ⟨p,pi,pa⟩ := align i a ai
    let sw := Equiv.swap (1,false) (p.symm h)
    let σ := sw.trans p
    have ix : σ (0,false)=i := by
      have dis : (0,false)≠p.symm h := fun eq => hi (by simpa [←eq,pi] using (p.apply_symm_apply h).symm)
      simpa [σ,sw,Equiv.swap_apply_of_ne_of_ne (show ((0:Fin 2),false)≠(1,false) by decide) dis] using pi
    have ax : σ (0,true)=a := by
      have dis : (0,true)≠p.symm h := fun eq => ha (by simpa [←eq,pa] using (p.apply_symm_apply h).symm)
      simpa [σ,sw,Equiv.swap_apply_of_ne_of_ne (show ((0:Fin 2),true)≠(1,false) by decide) dis] using pa
    have hx : σ (1,false)=h := by simp [σ,sw]
    apply strict_split dual (D.permuted σ) f s pair.natural_end
    · change 3≤price f (D.arm (σ (0,false))); rw [ix,three]
    · change 3≤price f (D.arm (σ (1,false))); rw [hx,four]; decide
    · exact valid
    · exact sat
    · exact geo
    · change load F (D.arm (σ (0,false)))=_; rwa [ix]
    · change load F (D.arm (σ (0,true)))≤_; rwa [ax]
    · change load F (D.arm (σ (1,false)))=_; rwa [hx]
  cases s <;> cases r <;> simp_all [dist]

end
end Multiflow.DoubleClique.Island.PriceThree
