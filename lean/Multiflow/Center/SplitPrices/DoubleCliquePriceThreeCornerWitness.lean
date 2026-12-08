import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCornerTurns

/-! A natural-end third corner always produces a genuine dual blocker
on the original vertex set. Only the first two integral slack levels
can obstruct the three specified simultaneous capacity reductions. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit PriceFour
open private shave from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private reprice from Multiflow.Existence.Splitting.DoubleCliqueShavingRegion
open private d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private index_ord from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem third_corner_blocker (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t b : Terminal n m} (pair : RootPair (f.val x) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (zero1 : f.val ((ports D).neighbor 1)=natural s) (zero3 : f.val ((ports D).neighbor 3)=natural s)
    (ordinary : ∀ j : Fin 4, j≠2 → CutParity.Ordinary B.G ((ports D).neighbor j)) :
    ∃ (g : Pinned B.G) (d : ℕ), (d=1 ∨ d=2) ∧
      pinnedCost B.c g=terminalCeiling B.G B.c + (d : ℝ) ∧
      12*d < 4*price g ((ports D).edge 0)+3*price g ((ports D).edge 1)+price g ((ports D).edge 3) := by
  let P := ports D
  let e := P.edge 0
  let p := P.edge 1
  let q := P.edge 3
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have ep : e≠p := inj.ne (by decide : (0 : Fin 4)≠1)
  have eq : e≠q := inj.ne (by decide : (0 : Fin 4)≠3)
  have pq : p≠q := inj.ne (by decide : (1 : Fin 4)≠3)
  let δ (j) := shave (G := B.G) e (2/3) j + shave (G := B.G) p (1/2) j + shave (G := B.G) q (1/6) j
  let C (j) := (B.c j : ℝ) - δ j
  have delta0 (j) : 0≤δ j := by unfold δ shave; split_ifs <;> norm_num
  have nonneg (j) : 0≤C j := by
    by_cases je : j=e
    · subst j; norm_num [C,δ,shave,ep,eq,B.one]
    by_cases jp : j=p
    · subst j; norm_num [C,δ,shave,ep.symm,pq,B.one]
    by_cases jq : j=q
    · subst j; norm_num [C,δ,shave,eq.symm,pq.symm,B.one]
    · simp [C,δ,shave,je,jp,jq]
  obtain ⟨F,g,nn,caps,best⟩ := dual B.G C nonneg
  have valid : Feasible B.G B.c F := ⟨nn,fun j => (caps j).trans (sub_le_self _ (delta0 j))⟩
  have below : value F < terminalCeiling B.G B.c := by
    by_contra! top
    have sat := (ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm top)
    apply no_original_third_stock B dual D f slack pair arm sb zero1 zero3 F valid sat
    · have h := caps e
      norm_num [C,δ,shave,ep,eq,B.one] at h
      exact h
    · have h := caps p
      norm_num [C,δ,shave,ep.symm,pq,B.one] at h
      exact h
    · have h := caps q
      norm_num [C,δ,shave,eq.symm,pq.symm,B.one] at h
      exact h
  change value F=SitePrice.fee (fun j => (B.c j : ℝ) - δ j) g at best
  rw [reprice] at best
  have pay : ShavingRegion.charge B δ g = (4*(price g e : ℝ)+3*(price g p : ℝ)+price g q)/12 := by
    unfold ShavingRegion.charge δ shave
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change (price g e : ℝ)/2*(2/3)+(price g p : ℝ)/2*(1/2)+(price g q : ℝ)/2*(1/6)=_
    ring
  have cen : g≠SaturatedCenter.pin B.G := by
    rintro rfl
    have fz (j : Fin 4) (hj : j≠2) : price (SaturatedCenter.pin B.G) (P.edge j)=0 := by
      have ord := index_ord D (slot j) (ordinary j hj)
      change IsOrdinaryEdge B.G (P.edge j) at ord
      simp [price,SaturatedCenter.pin_ordinary ord.1,SaturatedCenter.pin_ordinary ord.2,siteDist]
    rw [show price _ e=0 from fz 0 (by decide),show price _ p=0 from fz 1 (by decide),
      show price _ q=0 from fz 3 (by decide)] at pay
    obtain ⟨S,hS,ss⟩ := B.saturated
    have min := (SaturatedCenter.pin_minimum S hS ss).2
    linarith
  have gap := B.price_gap g cen
  obtain ⟨T,hT⟩ := pinnedCost_integer_of_euler B.c (fun v h => by rw [B.normal.2 v h]; decide) g
  let Q := ∑ t, degree B.G B.c (B.G.terminal t)
  have hQ : terminalCeiling B.G B.c=(Q : ℝ) := by simp [Q,terminalCeiling]
  have small (j) : (price g j : ℝ) ≤ 4 := d_le _ _
  have lt : pinnedCost B.c g < terminalCeiling B.G B.c+3 := by
    linarith only [below,best,pay,small e,small p,small q]
  rw [hT,hQ] at gap lt
  have lo : Q+1≤T := by exact_mod_cast gap
  have hi : T<Q+3 := by exact_mod_cast lt
  have shape : T=Q+1 ∨ T=Q+2 := by omega
  rcases shape with h|h
  all_goals rw [h,Nat.cast_add] at hT
  · refine ⟨g,1,Or.inl rfl,by simpa [hQ] using hT,?_⟩
    have h : (12 : ℝ) < 4*(price g e : ℝ)+3*(price g p : ℝ)+price g q := by
      rw [hQ] at below; norm_num at hT; linarith only [below,best,pay,hT]
    exact_mod_cast h
  · refine ⟨g,2,Or.inr rfl,by simpa [hQ] using hT,?_⟩
    have h : (24 : ℝ) < 4*(price g e : ℝ)+3*(price g p : ℝ)+price g q := by
      rw [hQ] at below; norm_num at hT; linarith only [below,best,pay,hT]
    exact_mod_cast h

end
end Multiflow.DoubleClique.Island.PriceThree
