import Multiflow.Center.Configuration.DoubleCliqueArmedShaving

/-! Simultaneous shaving of the ordinary ports of a one-arm four-port
star. Failure at one third leaves a tight original price one above
the ceiling, with selected doubled price seven or eight. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterCase
noncomputable section
open Finset
open scoped Classical
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)

private theorem zero_ordinary (S : Finset (Fin 2 × Bool)) (ord : ∀ i ∈ S, CutParity.Ordinary B.G (D.neighbor i)) :
    D.selectedScore S (SaturatedCenter.pin B.G) = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [D.length_arm,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary (ord i hi)]
  norm_num [siteDist]

private theorem selected_le_star (S : Finset (Fin 2 × Bool)) (f : Pinned B.G) :
    D.selectedScore S f ≤ D.starScore f :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => by unfold lengthOf; positivity)

private theorem large_exterior (S : Finset (Fin 2 × Bool)) (ord : ∀ i ∈ S, CutParity.Ordinary B.G (D.neighbor i))
    (f : Pinned B.G) (large : (S.card : ℝ) < D.selectedScore S f) :
    D.atSite f .center ≠ SaturatedCenter.pin B.G := by
  intro eq
  have small (i) (hi : i ∈ S) : lengthOf f.val (D.arm i) ≤ 1 := by
    have color : f.val (D.neighbor i) = .center := calc
      _ = (D.atSite f .center).val (D.neighbor i) := by simp [FourFork.atSite,D.away i]
      _ = (SaturatedCenter.pin B.G).val (D.neighbor i) := congrArg (fun h : Pinned B.G => h.val (D.neighbor i)) eq
      _ = .center := SaturatedCenter.pin_ordinary (ord i hi)
    rw [D.length_arm,color,siteDist_symm]
    cases f.val v <;> norm_num [siteDist]
  have light : D.selectedScore S f ≤ S.card := (sum_le_sum small).trans_eq (by simp)
  exact (not_lt_of_ge light) large

theorem partial_quarter_price (S : Finset (Fin 2 × Bool)) (ord : ∀ i ∈ S, CutParity.Ordinary B.G (D.neighbor i))
    (f : Pinned B.G) : terminalCeiling B.G B.c ≤ pinnedCost B.c f - (1/4)*D.selectedScore S f := by
  by_cases eq : f = SaturatedCenter.pin B.G
  · subst f
    obtain ⟨F,valid,sat⟩ := B.saturated
    rw [zero_ordinary B D S ord,(SaturatedCenter.pin_minimum F valid sat).2]
    simp
  by_cases small : D.selectedScore S f ≤ 4
  · linarith [B.price_gap f eq]
  have sz : S.card ≤ 4 := Finset.card_le_univ _
  have szR : (S.card : ℝ) ≤ 4 := by exact_mod_cast sz
  have gap := B.price_gap _ (large_exterior B D S ord f (szR.trans_lt (lt_of_not_ge small)))
  rw [D.oldPrice_eq,D.exterior_unchanged] at gap
  rw [D.oldPrice_eq]
  linarith only [gap,D.center_star_le f,selected_le_star B D S f,lt_of_not_ge small]

theorem stock_partial (S : Finset (Fin 2 × Bool)) (a : ℝ) (p0 : 0≤a) (p1 : a≤1) (dual : PinnedDuality B.G)
    (prices : ∀ f : Pinned B.G, terminalCeiling B.G B.c ≤ pinnedCost B.c f - a*D.selectedScore S f) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity S a e := by
  have bounds (e) : 0 ≤ D.shavedArmCapacity S a e ∧ D.shavedArmCapacity S a e ≤ (B.c e : ℝ) := by
    unfold FourFork.shavedArmCapacity
    rw [B.one,Nat.cast_one]
    split
    · exact ⟨sub_nonneg.mpr p1,sub_le_self _ p0⟩
    · exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨F,f,nn,cap,tight⟩ := dual _ (fun e => (bounds e).1)
  have valid : Feasible B.G B.c F := ⟨nn,fun e => (cap e).trans (bounds e).2⟩
  rw [D.partial_price] at tight
  refine ⟨F,valid,(ceiling_iff_saturated valid).mp ?_,cap⟩
  exact (value_le_ceiling valid).antisymm ((prices f).trans_eq tight.symm)

theorem partial_quarter_stock (S : Finset (Fin 2 × Bool)) (ord : ∀ i ∈ S, CutParity.Ordinary B.G (D.neighbor i))
    (dual : PinnedDuality B.G) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity S (1/4) e :=
  stock_partial B D S _ (by norm_num) (by norm_num) dual (partial_quarter_price B D S ord)

private theorem selected_half (S : Finset (Fin 2 × Bool)) (f : Pinned B.G) :
    ∃ k : ℕ, 2 * D.selectedScore S f = k := by
  refine ⟨∑ i ∈ S, siteDist (f.val v) (f.val (D.neighbor i)),?_⟩
  simp only [FourFork.selectedScore,D.length_arm,mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  ring


theorem one_arm_obstruction (i : Fin 2 × Bool) (s : Terminal n m)
    (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → CutParity.Ordinary B.G (D.neighbor j)) (f : Pinned B.G)
    (bad : pinnedCost B.c f - (1/3)*D.selectedScore (univ.erase i) f < terminalCeiling B.G B.c) :
    pinnedCost B.c f = terminalCeiling B.G B.c + 1 ∧
      (2 * D.selectedScore (univ.erase i) f = 7 ∨ 2 * D.selectedScore (univ.erase i) f = 8) ∧
      siteDist (f.val v) (natural s) ≤ 1 ∧ (∀ z, D.starScore f ≤ D.starScore (D.atSite f z)) := by
  let S := (univ : Finset (Fin 2 × Bool)).erase i
  change pinnedCost B.c f - (1/3)*D.selectedScore S f < terminalCeiling B.G B.c at bad
  have card : S.card = 3 := by simp [S,card_erase_of_mem]
  have ord (j) (hj : j ∈ S) := ordinary j (mem_erase.mp hj).1
  have canonical : f ≠ SaturatedCenter.pin B.G := by
    intro eq
    subst f
    obtain ⟨H,cH,sH⟩ := B.saturated
    rw [zero_ordinary B D S ord,(SaturatedCenter.pin_minimum H cH sH).2] at bad
    linarith
  have gap := B.price_gap f canonical
  have high : 3 < D.selectedScore S f := by linarith only [gap,bad]
  have outside := large_exterior B D S ord f (by simpa [card] using high)
  have light : D.selectedScore S f ≤ 6 := by
    calc
      _ ≤ ∑ _j ∈ S, (2:ℝ) := sum_le_sum fun j _ => length_le_two f.val (D.arm j)
      _ = _ := by norm_num [card]
  have eu : InnerEuler B.G B.c := by
    intro x ox
    rw [B.normal.2 x ox]
    exact ⟨2,rfl⟩
  obtain ⟨H,cH,sH⟩ := B.saturated
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler B.c eu (SaturatedCenter.pin B.G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler B.c eu f
  rw [(SaturatedCenter.pin_minimum H cH sH).2] at ha
  have ub : (b:ℝ) < (a:ℝ) + 2 := by linarith only [light,bad,ha,hb]
  have ubN : b < a+2 := by exact_mod_cast ub
  have le : (b:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (show b ≤ a+1 by omega)
  have price : pinnedCost B.c f = terminalCeiling B.G B.c + 1 := by linarith only [le,gap,ha,hb]
  have minimum (z : Site n m) : D.starScore f ≤ D.starScore (D.atSite f z) := by
    have neq : D.atSite f z ≠ SaturatedCenter.pin B.G := by
      intro eq
      apply outside
      apply Subtype.ext
      funext x
      by_cases hx : x = v
      · subst x
        rw [D.atSite_here,SaturatedCenter.pin_ordinary D.ordinary]
      · have hx' := congrArg (fun h : Pinned B.G => h.val x) eq
        simpa [FourFork.atSite,hx] using hx'
    have comp := B.price_gap _ neq
    rw [D.oldPrice_eq,D.exterior_unchanged] at comp
    linarith only [D.oldPrice_eq f,price,comp]
  have star := (minimum .center).trans (D.center_star_le f)
  have subtotal := selected_le_star B D S f
  obtain ⟨k,hk⟩ := selected_half B D S f
  have loR : 6 < (k:ℝ) := by linarith only [hk,high]
  have hiR : (k:ℝ) ≤ 8 := by linarith only [hk,subtotal,star]
  have loN : 6 < k := by exact_mod_cast loR
  have hiN : k ≤ 8 := by exact_mod_cast hiR
  have either : k=7 ∨ k=8 := by omega
  have total : D.selectedScore S f + lengthOf f.val (D.arm i) = D.starScore f :=
    sum_erase_add _ _ (mem_univ i)
  rw [D.length_arm,own,f.property] at total
  have nearR : (siteDist (f.val v) (natural s) : ℝ) < 2 := by linarith only [star,total,high]
  have near : siteDist (f.val v) (natural s) < 2 := by exact_mod_cast nearR
  refine ⟨price,?_,by omega,minimum⟩
  change 2 * D.selectedScore S f = 7 ∨ 2 * D.selectedScore S f = 8
  rw [hk]
  rcases either with rfl|rfl <;> norm_num

/-- All three ordinary edges admit a common one-third spare unless
an original, integer-gap pin of one of the two precise early types exists. -/
theorem one_arm_third_alternative (i : Fin 2 × Bool) (s : Terminal n m)
    (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → CutParity.Ordinary B.G (D.neighbor j))
    (dual : PinnedDuality B.G) :
    let S := (univ : Finset (Fin 2 × Bool)).erase i
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity S (1/3) e) ∨
    ∃ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 ∧
      (2 * D.selectedScore S f = 7 ∨ 2 * D.selectedScore S f = 8) ∧
      siteDist (f.val v) (natural s) ≤ 1 ∧
      (∀ z, D.starScore f ≤ D.starScore (D.atSite f z)) := by
  let S := (univ : Finset (Fin 2 × Bool)).erase i
  change (∃ F, _ ∧ _ ∧ ∀ e, load F e ≤ D.shavedArmCapacity S (1/3) e) ∨ _
  by_cases possible : ∀ f : Pinned B.G,
      terminalCeiling B.G B.c ≤ pinnedCost B.c f - (1/3)*D.selectedScore S f
  · exact Or.inl (stock_partial B D S _ (by norm_num) (by norm_num) dual possible)
  right
  push_neg at possible
  obtain ⟨f,bad⟩ := possible
  exact ⟨f, one_arm_obstruction B D i s own ordinary f bad⟩

end
end Multiflow.DoubleClique.Island.CenterCase
