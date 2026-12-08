import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCornerClosure
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialShave
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInteriorPartners
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInteriorBudget
import Multiflow.Existence.InternalEdges.DoubleCliqueSaturatedMeet

/-! A finite first-tight-pin argument along the physical three-edge
segment. From the equal one-sixth shoulder reductions we move by
31/96 on the first shoulder and 1/96 on the second. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit PriceFour ShavingRegion
open private shave from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private reprice from Multiflow.Existence.Splitting.DoubleCliqueShavingRegion
variable {n m : ℕ} (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}

theorem owner_segment (dual : ∀ H : Network n m, PinnedDuality H)
    (D : FourFork B.G B.c v) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t b : Terminal n m} (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (zero1 : f.val ((ports D).neighbor 1)=natural s) (zero3 : f.val ((ports D).neighbor 3)=natural s)
    (ord : ∀ j : Fin 4, j≠2 → CutParity.Ordinary B.G ((ports D).neighbor j))
    (start : FullStock B.G B.c (initialReduction D (slot 0) (slot 1) (slot 3)))
    (quiet : ∀ (F : Stock B.G), Feasible B.G B.c F → SaturatedPairing B.G B.c F →
      (∀ j, load F j≤(B.c j:ℝ)-initialReduction D (slot 0) (slot 1) (slot 3) j) →
      ∀ g : Pinned B.G, loss B.G (initialReduction D (slot 0) (slot 1) (slot 3)) g =
        pinnedCost B.c g-terminalCeiling B.G B.c →
      price g ((ports D).edge 1)=0 ∧ price g ((ports D).edge 3)=0) : False := by
  let P := ports D
  let e := P.edge 0
  let p := P.edge 1
  let q := P.edge 3
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have ep : e≠p := inj.ne (by decide : (0 : Fin 4)≠1)
  have eq : e≠q := inj.ne (by decide : (0 : Fin 4)≠3)
  have pq : p≠q := inj.ne (by decide : (1 : Fin 4)≠3)
  let a := initialReduction D (slot 0) (slot 1) (slot 3)
  let d (j) := shave (G:=B.G) p (31/96) j + shave (G:=B.G) q (1/96) j
  let δ (k : ℝ) := interpolate (G:=B.G) a d k
  let X (k : ℝ) := 1/6+k*(31/96)
  let Y (k : ℝ) := 1/6+k*(1/96)
  have adef (j) : a j=(if j=e then 2/3 else 0)+(if j=p then 1/6 else 0)+(if j=q then 1/6 else 0) := rfl
  have ddef (j) : d j=(if j=p then 31/96 else 0)+(if j=q then 1/96 else 0) := rfl
  have slots (k : ℝ) : δ k e=2/3 ∧ δ k p=X k ∧ δ k q=Y k := by
    dsimp only [δ,interpolate]
    simp [adef,ddef,ep,eq,pq,ep.symm,eq.symm,pq.symm,X,Y]
  have rest (k : ℝ) (j) (je : j≠e) (jp : j≠p) (jq : j≠q) : δ k j=0 := by
    simp [δ,interpolate,adef,ddef,je,jp,jq]
  have shape (k : ℝ) (j) : δ k j=shave (G:=B.G) e (2/3) j + shave (G:=B.G) p (X k) j + shave (G:=B.G) q (Y k) j := by
    by_cases je : j=e
    · subst j; rw [(slots k).1]; simp [shave,ep,eq]
    by_cases jp : j=p
    · subst j; rw [(slots k).2.1]; simp [shave,ep.symm,pq]
    by_cases jq : j=q
    · subst j; rw [(slots k).2.2]; simp [shave,eq.symm,pq.symm]
    simp [rest k _ je jp jq,shave,je,jp,jq]
  have bill (k : ℝ) (h : Pinned B.G) : 2*loss B.G (δ k) h =
      (2/3 : ℝ)*price h e+X k*price h p+Y k*price h q := by
    simp only [loss,shape,shave,mul_add,sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    simp only [show ∀ j, lengthOf h.val j=(price h j : ℝ)/2 from fun _ => rfl]
    ring
  have an (j) : 0≤a j := by rw [adef]; split_ifs <;> norm_num
  have dn (j) : 0≤d j := by rw [ddef]; split_ifs <;> norm_num
  have bound (j) : a j+d j≤(B.c j : ℝ) := by
    have lim : δ 1 j≤1 := by
      by_cases je : j=e
      · rw [je,(slots _).1]; norm_num
      by_cases jp : j=p
      · rw [jp,(slots _).2.1]; norm_num [X]
      by_cases jq : j=q
      · rw [jq,(slots _).2.2]; norm_num [Y]
      rw [rest _ _ je jp jq]; norm_num
    simpa [δ,interpolate,B.one] using lim
  rcases first_tight_pin B.G B.c (dual _) a d an dn bound start with done|⟨k,g,kn,kl,gain,paid,F,valid,sat,caps⟩
  · obtain ⟨F,valid,sat,caps⟩ := done
    apply no_near_third_stock B dual D f slack pair arm sb zero1 zero3 F valid sat
    · have h := caps e; change load F e ≤ (B.c e : ℝ)-δ 1 e at h; rw [(slots _).1,B.one] at h; linarith
    · have h := caps p; change load F p ≤ (B.c p : ℝ)-δ 1 p at h; rw [(slots _).2.1,B.one] at h; norm_num [X] at h ⊢; exact h
    · have h := caps q; change load F q ≤ (B.c q : ℝ)-δ 1 q at h; rw [(slots _).2.2,B.one] at h; norm_num [Y] at h ⊢; exact h
  have active : 0<price g p ∨ 0<price g q := by
    by_contra! none
    have p0 := Nat.eq_zero_of_le_zero none.1
    have q0 := Nat.eq_zero_of_le_zero none.2
    simp only [loss,ddef,mul_add,sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true] at gain
    change 0 < (price g p:ℝ)/2*(31/96)+(price g q:ℝ)/2*(1/96) at gain
    rw [p0,q0] at gain; norm_num at gain
  have positive : 0<k := by
    rcases kn.eq_or_lt with zero|positive
    · subst k
      have plain : δ 0=a := by funext j; simp [δ,interpolate]
      change loss B.G (δ 0) g=_ at paid
      change ∀ j,load F j≤(B.c j:ℝ)-δ 0 j at caps
      rw [plain] at paid caps
      obtain ⟨sp,sq⟩ := quiet F valid sat caps g paid
      rcases active with bad|bad
      · exact False.elim (sp.not_gt bad)
      · exact False.elim (sq.not_gt bad)
    · exact positive
  have main : load F e≤1/3 := by
    have h := caps e; change load F e≤(B.c e:ℝ)-δ k e at h; rw [(slots _).1,B.one] at h; linarith
  have smallp : load F p<5/6 := by
    have h := caps p; change load F p≤(B.c p:ℝ)-δ k p at h; rw [(slots _).2.1,B.one] at h; dsimp [X] at h; linarith only [positive,h]
  have smallq : load F q<5/6 := by
    have h := caps q; change load F q≤(B.c q:ℝ)-δ k q at h; rw [(slots _).2.2,B.one] at h; dsimp [Y] at h; linarith only [positive,h]
  have three : price f e=3 := (price_arm D f (slot 0)).trans pair.price_three
  obtain ⟨third,geo⟩ := tight_at_third B f slack e three F valid sat main
  have turns := interior_partners B dual D f F valid sat geo pair arm sb third smallp smallq
  have z1 : price f p=0 := by
    change price f (D.arm (slot 1))=0
    rw [price_arm,pair.natural_end,show f.val (D.neighbor (slot 1))=natural s from zero1]
    exact (siteDist_eq_zero _ _).mpr rfl
  have z3 : price f q=0 := by
    change price f (D.arm (slot 3))=0
    rw [price_arm,pair.natural_end,show f.val (D.neighbor (slot 3))=natural s from zero3]
    exact (siteDist_eq_zero _ _).mpr rfl
  let C (j) := (B.c j : ℝ)-δ k j
  have nn (j) : 0≤C j := by
    apply sub_nonneg.mpr
    exact (add_le_add_left (by simpa using mul_le_mul_of_nonneg_right kl.le (dn j)) _).trans (bound j)
  have fee (h : Pinned B.G) : SitePrice.fee C h=pinnedCost B.c h-loss B.G (δ k) h := reprice B _ _
  have fg : SitePrice.fee C g=terminalCeiling B.G B.c := by rw [fee,paid]; ring
  have ff : SitePrice.fee C f=terminalCeiling B.G B.c := by
    have h := bill k f; rw [three,z1,z3] at h; norm_num at h; rw [fee,slack]; linarith
  apply interior_blocker B D f g pair (ord 0 (by decide)) (ord 1 (by decide)) (ord 3 (by decide)) F sat geo turns
    (X:=X k) (Y:=Y k) (by dsimp [X]; positivity) (by dsimp [Y]; positivity)
    (by dsimp [X,Y]; linarith only [kl]) _ active
  intro h allowed
  obtain ⟨hf,hgeo,_⟩ := saturated_meet B.G B.c (δ k) F valid sat caps nn f g ff fg h allowed
  exact ⟨hgeo,by rw [fee] at hf; linarith only [bill k h,hf]⟩

end
end Multiflow.DoubleClique.Island.PriceThree
