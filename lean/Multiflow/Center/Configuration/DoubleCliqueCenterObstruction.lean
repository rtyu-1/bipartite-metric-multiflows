import Multiflow.Existence.Reductions.DoubleCliqueNoSleeveComponents
import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides

/-! Root degrees at a remaining saturated center obstruction. -/
namespace Multiflow.DoubleClique.NoSleeves

open Island CutParity

private theorem three_positive {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ)
    (strict : ∀ i, 2 * a i < ∑ j, a j) :
    3 ≤ (Finset.univ.filter (fun i => 0 < a i)).card := by
  classical
  let S := Finset.univ.filter (fun i => 0 < a i)
  let total := ∑ i, a i
  have pos : 0 < total := (Nat.zero_le _).trans_lt (strict ⟨0,hr⟩)
  have sumS : ∑ i ∈ S, a i = total := by
    change (∑ i ∈ Finset.univ.filter (fun i => 0 < a i), a i) = ∑ i, a i
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < a i
    · simp [h]
    · simp [Nat.eq_zero_of_not_pos h]
  have live : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro h
    rw [h,Finset.sum_empty] at sumS
    omega)
  obtain ⟨i,hi⟩ := live
  have enough : 2 * total < S.card * total := calc
    2 * total = ∑ j ∈ S, 2 * a j := by rw [← Finset.mul_sum,sumS]
    _ < ∑ _j ∈ S, total := Finset.sum_lt_sum (fun j _ => (strict j).le) ⟨i,hi,strict i⟩
    _ = S.card * total := by simp
  by_contra! short
  have small : S.card ≤ 2 := by change (Finset.univ.filter (fun i => 0 < a i)).card ≤ 2; omega
  exact (not_le_of_gt enough) (Nat.mul_le_mul_right total small)

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)

/-- A failure on the full graph yields an actual saturated real stock and
excludes every half-grid saturated stock on the one center part. -/
theorem centerPart_failure (two : EulerBound 2 m 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v)) (bad : ¬ GridOpt G c 2) :
    (∃ v, Ordinary G v ∧ f.val v = .center) ∧
    let d := partCapacity (residual G c) f .center
    ∃ F : Stock G, Feasible G d F ∧ SaturatedPairing G d F ∧
      ¬ ∃ H : Stock G, Feasible G d H ∧ SaturatedPairing G d H ∧ OnGrid 2 H := by
  classical
  let d := partCapacity (residual G c) f .center
  have failure := fun h => bad (of_center_part c two even dual no f hf core h)
  constructor
  · by_contra h
    exact failure (fun center => (h center).elim)
  · by_contra missing
    apply failure
    intro _ F valid sat
    by_contra excluded
    exact missing ⟨F,valid,sat,excluded⟩

/-- All remaining center obstructions have three or more positive-degree
roots of each color and strict balance at every root. -/
theorem centerPart_strict (hn : 0 < n) (hm : 0 < m) (twoRed : EulerBound 2 m 1)
    (twoBlue : EulerBound 2 n 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v)) (bad : ¬ GridOpt G c 2) :
    let d := partCapacity (residual G c) f .center
    let red := fun i : Fin n => degree G d (G.terminal (.inl i))
    let blue := fun i : Fin m => degree G d (G.terminal (.inr i))
    (∃ v, Ordinary G v ∧ f.val v = .center) ∧ InnerEuler G d ∧
      (∃ F : Stock G, Feasible G d F ∧ SaturatedPairing G d F) ∧
      (¬ ∃ H : Stock G, Feasible G d H ∧ SaturatedPairing G d H ∧ OnGrid 2 H) ∧
      (∀ i, 2 * red i < ∑ j, red j) ∧ (∀ i, 2 * blue i < ∑ j, blue j) ∧
      3 ≤ (Finset.univ.filter (fun i => 0 < red i)).card ∧
      3 ≤ (Finset.univ.filter (fun i => 0 < blue i)).card := by
  let d := partCapacity (residual G c) f .center
  let red (i : Fin n) := degree G d (G.terminal (.inl i))
  let blue (i : Fin m) := degree G d (G.terminal (.inr i))
  obtain ⟨center,F,valid,sat,excluded⟩ := centerPart_failure c twoRed even dual no f hf core bad
  have eu := centerPart_innerEuler c even no f hf
  have noIntegral : ¬ ∃ H : Stock G, Feasible G d H ∧ SaturatedPairing G d H ∧ OnGrid 1 H := by
    rintro ⟨H,hv,hs,hg⟩
    apply excluded
    refine ⟨H,hv,hs,?_⟩
    intro z hz
    obtain ⟨s,hh⟩ := hg z hz
    simp only [Nat.cast_one,one_mul] at hh
    exact ⟨2*s,by simp [hh]⟩
  have sr (i) : 2 * red i < ∑ j, red j := by
    apply lt_of_le_of_ne (saturated_red_degree_le valid sat i)
    intro eq
    exact noIntegral (Pooling.integral_saturation_of_dominant_red twoRed d eu i eq F valid sat)
  have sb (i) : 2 * blue i < ∑ j, blue j := by
    apply lt_of_le_of_ne (Pooling.saturated_blue_degree_le valid sat i)
    intro eq
    exact noIntegral (Pooling.integral_saturation_of_dominant_blue twoBlue d eu i eq F valid sat)
  exact ⟨center,eu,⟨F,valid,sat⟩,excluded,sr,sb,three_positive hn red sr,three_positive hm blue sb⟩

end Multiflow.DoubleClique.NoSleeves
