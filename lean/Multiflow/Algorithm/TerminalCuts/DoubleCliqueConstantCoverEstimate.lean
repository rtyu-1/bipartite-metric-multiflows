import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverLP

/-! The integer gap between optimal and nonoptimal labeling bills controls
the capped reward of every edge missed by an optimal common threshold. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery
variable {n m : ℕ} {G : Network n m}

private theorem indicator_sum (U S : Finset (Fin G.nE)) (sub : S ⊆ U) :
    (∑ e : U, if e.val ∈ S then (1:ℝ) else 0) = S.card := by
  classical
  rw [Finset.sum_coe_sort U (fun e => if e ∈ S then (1:ℝ) else 0), ← Finset.sum_filter]
  have h : U.filter (· ∈ S) = S := by
    ext e; exact Finset.mem_filter.trans ⟨And.right,fun he => ⟨sub he,he⟩⟩
  simp only [h,Finset.sum_const,nsmul_eq_mul,mul_one]

open private mem_support from Multiflow.Optimization.Pricing.DoubleCliqueBatchPriceQuery in
theorem threshold_cover {ι : Type*} [Fintype ι] (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nE)) (live : ∀ e ∈ U, 0 < c e)
    (f₀ : Pinned G) (opt : f₀ ∈ minimizers G c)
    (f : ι → Pinned G) (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (l : Fin G.nE → ℝ) (z : U → ℝ)
    (dom : ∀ e, (∑ i, w i * (edgeLength (f i) e : ℝ)) ≤ l e)
    (cap : ∀ e, z e ≤ 1 ∧ z e ≤ U.card * l e)
    (near : 8 * (((support c U).card : ℝ) - (penalty U.card : ℝ) * (bill c f₀ : ℝ)) <
      8 * ((∑ e, z e) - (penalty U.card : ℝ) * ∑ e, (c e : ℝ) * l e) + 1) :
    ∀ e ∈ support c U, ∃ i, bill c (f i) = bill c f₀ ∧ 0 < edgeLength (f i) e := by
  classical
  let W := bill c f₀
  let avg (e : Fin G.nE) := ∑ i, w i * (edgeLength (f i) e : ℝ)
  let B := ∑ i, w i * (bill c (f i) : ℝ)
  let T := ∑ e, (c e : ℝ) * l e
  have minbill (i : ι) : W ≤ bill c (f i) := (minimum_iff c f₀).1 opt _
  have meanW : ∑ i, w i * (W : ℝ) = W := by rw [← Finset.sum_mul,total,one_mul]
  have lower : (W : ℝ) ≤ B := by
    rw [← meanW]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast minbill i) (nonneg i)
  have sumCost : ∑ e, (c e : ℝ) * avg e = B := by
    simp only [B,avg,bill,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have waste : ∑ e, (c e : ℝ) * (l e - avg e) = T - B := by
    simp only [mul_sub,Finset.sum_sub_distrib,sumCost,T]
  have nn (e : Fin G.nE) : 0 ≤ (c e : ℝ) * (l e - avg e) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (dom e))
  have leT : B ≤ T := by
    have := Finset.sum_nonneg (s:=Finset.univ) fun e _ => nn e
    rw [waste] at this; linarith
  have missed (e : U) (h : ¬∃ i, bill c (f i) = W ∧ 0 < edgeLength (f i) e) :
      l e ≤ 5 * (T - W) := by
    have edge (i : ι) : (edgeLength (f i) e : ℝ) ≤ 4 * ((bill c (f i) : ℝ) - W) := by
      by_cases equal : bill c (f i) = W
      · have zero : edgeLength (f i) e = 0 := by
          by_contra neq; exact h ⟨i,equal,Nat.pos_of_ne_zero neq⟩
        simp [equal,zero]
      · have gap : W + 1 ≤ bill c (f i) := by have := minbill i; omega
        have big : (W : ℝ) + 1 ≤ bill c (f i) := by exact_mod_cast gap
        have small : (edgeLength (f i) e : ℝ) ≤ 4 := by exact_mod_cast edgeLength_le_four (f i) e
        linarith
    have ave : avg e ≤ 4 * (B - W) := calc
      _ ≤ ∑ i, 4 * (w i * (bill c (f i) : ℝ) - w i * W) := by
        apply Finset.sum_le_sum; intro i _
        convert mul_le_mul_of_nonneg_left (edge i) (nonneg i) using 1
        ring
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_sub_distrib,meanW]
    have loc := Finset.single_le_sum (s:=Finset.univ) (fun i _ => nn i) (Finset.mem_univ e.val)
    rw [waste] at loc
    have unit : (1:ℝ) ≤ c e := by exact_mod_cast live e e.2
    have diff := mul_le_mul_of_nonneg_right unit (sub_nonneg.mpr (dom e))
    rw [one_mul] at diff
    linarith
  intro e he
  by_contra absent
  let F := support c U
  let S := F.erase e
  have inF : e ∈ F := he
  have sub : S ⊆ U := fun _ h => (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have miss (j : U) (hj : j.val ∉ S) : ¬∃ i, bill c (f i) = W ∧ 0 < edgeLength (f i) j := by
    rintro ⟨i,hi,hp⟩
    by_cases eq : j.val = e
    · exact absent ⟨i,hi,eq ▸ hp⟩
    have opti : f i ∈ minimizers G c := (minimum_iff c _).2 fun g => by
      rw [hi]; exact (minimum_iff c _).1 opt g
    exact hj (Finset.mem_erase.mpr ⟨eq,Finset.mem_filter.mpr ⟨j.2,(mem_support c j).2 ⟨f i,opti,hp⟩⟩⟩)
  have slack : 0 ≤ T - W := sub_nonneg.mpr (lower.trans leT)
  have cube : 5 * (U.card : ℝ)^2 ≤ (penalty U.card : ℝ) := by
    simp only [penalty,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    nlinarith [sq_nonneg (U.card : ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) 3,
      Nat.cast_nonneg (α:=ℝ) U.card]
  have bounds (j : U) : z j ≤ (if j.val ∈ S then 1 else 0) + U.card * (5 * (T - W)) := by
    by_cases hj : j.val ∈ S
    · rw [if_pos hj]; exact (cap j).1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hj,zero_add]
      exact (cap j).2.trans (mul_le_mul_of_nonneg_left (missed j (miss j hj)) (Nat.cast_nonneg _))
  have sumB := Finset.sum_le_sum (s:=Finset.univ) fun j _ => bounds j
  rw [Finset.sum_add_distrib,indicator_sum U S sub] at sumB
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sumB
  have card : S.card + 1 = F.card := Finset.card_erase_add_one inF
  have eq : (S.card : ℝ) + 1 = F.card := by exact_mod_cast card
  change 8 * ((F.card : ℝ) - (penalty U.card : ℝ) * W) <
    8 * ((∑ e, z e) - (penalty U.card : ℝ) * T) + 1 at near
  nlinarith only [sumB,near,eq,mul_le_mul_of_nonneg_right cube slack]

end Multiflow.DoubleClique.ConstantCover
