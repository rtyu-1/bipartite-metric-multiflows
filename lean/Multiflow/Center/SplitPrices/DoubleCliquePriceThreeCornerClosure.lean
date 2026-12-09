import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCornerWitness

/-! On an inner Eulerian unit network the cost of the exact third corner
is a multiple of one twelfth. Moving its two shoulder capacities by
one ninety-sixth changes every pin cost by at most one forty-eighth. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit PriceFour
open private shave from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private reprice from Multiflow.Existence.Splitting.DoubleCliqueShavingRegion
open private d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}

private def shoulderShave (D : FourFork B.G B.c v) (u : ℝ) (j : Fin B.G.nE) : ℝ :=
  shave ((ports D).edge 0) (2/3) j +
  shave ((ports D).edge 1) (1/2-u) j + shave ((ports D).edge 3) (1/6+u) j

private theorem shoulderCharge (D : FourFork B.G B.c v) (u : ℝ) (g : Pinned B.G) :
    ShavingRegion.charge B (shoulderShave B D u) g =
      (4*(price g ((ports D).edge 0) : ℝ)+3*price g ((ports D).edge 1)+price g ((ports D).edge 3))/12
        + u*((price g ((ports D).edge 3) : ℝ)-price g ((ports D).edge 1))/2 := by
  unfold ShavingRegion.charge shoulderShave shave
  simp only [mul_add, Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [show ∀ j, lengthOf g.val j=(price g j : ℝ)/2 from fun _ => rfl]
  ring

theorem close_third_corner (dual : PinnedDuality B.G) (D : FourFork B.G B.c v)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (main : load F ((ports D).edge 0)≤1/3)
    (first : load F ((ports D).edge 1)≤1/2+1/96)
    (last : load F ((ports D).edge 3)≤5/6-1/96) :
    ∃ K : Stock B.G, Feasible B.G B.c K ∧ SaturatedPairing B.G B.c K ∧
      load K ((ports D).edge 0)≤1/3 ∧ load K ((ports D).edge 1)≤1/2 ∧ load K ((ports D).edge 3)≤5/6 := by
  let P := ports D
  let e := P.edge 0
  let p := P.edge 1
  let q := P.edge 3
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have ep : e≠p := inj.ne (by decide : (0 : Fin 4)≠1)
  have eq : e≠q := inj.ne (by decide : (0 : Fin 4)≠3)
  have pq : p≠q := inj.ne (by decide : (1 : Fin 4)≠3)
  let C (u : ℝ) (j) := (B.c j : ℝ)-shoulderShave B D u j
  have casesC (u : ℝ) (j) : C u j = (B.c j : ℝ) -
      ((if j=e then 2/3 else 0) + (if j=p then 1/2-u else 0) + (if j=q then 1/6+u else 0)) := rfl
  have ce (u : ℝ) : C u e=1/3 := by rw [casesC]; norm_num [ep,eq,B.one]
  have cp (u : ℝ) : C u p=1/2+u := by rw [casesC]; simp [ep.symm,pq,B.one]; ring
  have cq (u : ℝ) : C u q=5/6-u := by rw [casesC]; simp [eq.symm,pq.symm,B.one]; ring
  have other (u : ℝ) (j) (he : j≠e) (hp : j≠p) (hq : j≠q) : C u j=B.c j := by
    rw [casesC]; simp [he,hp,hq]
  have fits (j) : load F j≤C (1/96) j := by
    by_cases h : j=e
    · rw [h,ce]; exact main
    by_cases k : j=p
    · rw [k,cp]; exact first
    by_cases a : j=q
    · rw [a,cq]; exact last
    rw [other _ _ h k a]; exact valid.2 _
  have rangeC (j) : 0≤C 0 j ∧ C 0 j≤(B.c j : ℝ) := by
    by_cases h : j=e
    · rw [h,ce,B.one]; norm_num
    by_cases k : j=p
    · rw [k,cp,B.one]; norm_num
    by_cases a : j=q
    · rw [a,cq,B.one]; norm_num
    rw [other _ _ h k a]; exact ⟨Nat.cast_nonneg _,le_rfl⟩
  obtain ⟨K,g,kn,kcap,tight⟩ := dual (C 0) (fun j => (rangeC j).1)
  have kvalid : Feasible B.G B.c K := ⟨kn,fun j => (kcap j).trans (rangeC j).2⟩
  have near := realWeakDuality _ (pinned_admissible g.val g.property) F valid.1 _ fits
  change value F ≤ SitePrice.fee (fun j => (B.c j : ℝ) - shoulderShave B D (1/96) j) g at near
  change value K = SitePrice.fee (fun j => (B.c j : ℝ) - shoulderShave B D 0 j) g at tight
  rw [reprice,shoulderCharge,(ceiling_iff_saturated valid).mpr sat] at near
  rw [reprice,shoulderCharge] at tight
  obtain ⟨T,hT⟩ := pinnedCost_integer_of_euler B.c (fun z hz => by rw [B.normal.2 z hz]; decide) g
  let N := ∑ t, degree B.G B.c (B.G.terminal t)
  have ceil : terminalCeiling B.G B.c=(N : ℝ) := by simp [N,terminalCeiling]
  let A := 4*price g e+3*price g p+price g q
  have castA : (A : ℝ)=4*(price g e : ℝ)+3*price g p+price g q := by norm_cast
  change terminalCeiling B.G B.c ≤ pinnedCost B.c g - ((4*(price g e : ℝ)+3*price g p+price g q)/12
    + (1/96)*((price g q : ℝ)-price g p)/2) at near
  change value K = pinnedCost B.c g - ((4*(price g e : ℝ)+3*price g p+price g q)/12
    + 0*((price g q : ℝ)-price g p)/2) at tight
  rw [←castA,hT,ceil] at near
  rw [←castA,hT] at tight
  have p4 : (price g p : ℝ)≤4 := d_le _ _
  have q0 : 0≤(price g q : ℝ) := Nat.cast_nonneg _
  have bound : 12*(N : ℝ)+A < 12*T+1 := by linarith only [near,p4,q0]
  have discrete : 12*N+A<12*T+1 := by exact_mod_cast bound
  have closed : 12*(N : ℝ)+A≤12*T := by exact_mod_cast (show 12*N+A≤12*T by omega)
  have top : terminalCeiling B.G B.c ≤ value K := by rw [ceil]; linarith only [closed,tight]
  exact ⟨K,kvalid,(ceiling_iff_saturated kvalid).mp ((value_le_ceiling kvalid).antisymm top),
    (kcap e).trans_eq (ce 0),(kcap p).trans_eq (by simp [cp]),(kcap q).trans_eq (by simp [cq])⟩

theorem no_near_third_stock (dual : ∀ H : Network n m, PinnedDuality H)
    (D : FourFork B.G B.c v) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t b : Terminal n m} (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (zero1 : f.val ((ports D).neighbor 1)=natural s) (zero3 : f.val ((ports D).neighbor 3)=natural s)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (main : load F ((ports D).edge 0)≤1/3)
    (first : load F ((ports D).edge 1)≤1/2+1/96)
    (last : load F ((ports D).edge 3)≤5/6-1/96) : False := by
  obtain ⟨K,kv,ks,ke,kp,kq⟩ := close_third_corner B (dual _) D F valid sat main first last
  exact no_original_third_stock B dual D f slack pair arm sb zero1 zero3 K kv ks ke kp kq

end
end Multiflow.DoubleClique.Island.PriceThree
