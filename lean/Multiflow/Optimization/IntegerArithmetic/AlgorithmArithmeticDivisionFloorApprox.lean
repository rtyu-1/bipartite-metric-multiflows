import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionCounts
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGInteger
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

/-! Truncated Euclidean reciprocity for cyclic interval counts. Once the
remaining summation length is small, sum its affine summand directly over
ℚ. Each omitted floor has error less than one. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset
open private slope_pos slope_eq height_eq intercept_eq constant_eq normalize dual_rows height_le frame_work from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloor

structure Estimate where
  value : ℚ
  work : ℕ
  calls : ℕ

private def smooth (n m a b : ℕ) : ℚ :=
  ((a:ℚ)*n*(n-1 : ℕ)/2 + (b:ℚ)*n)/m

private theorem triangular (n : ℕ) : (∑ i ∈ range n, (i:ℚ)) = (n:ℚ)*(n-1:ℕ)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).2
  rw [←Nat.cast_sum]
  exact_mod_cast Finset.sum_range_id_mul_two n

private theorem smooth_sum (n m a b : ℕ) : smooth n m a b = ∑ i ∈ range n, (((a*i+b:ℕ):ℚ)/m) := by
  simp only [div_eq_mul_inv,← Finset.sum_mul,Nat.cast_add,Nat.cast_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,triangular,smooth]
  ring

private theorem smooth_error (n m a b : ℕ) (hm : 0<m) :
    0 ≤ smooth n m a b - (floorTotal n m a b:ℚ) ∧
      smooth n m a b - (floorTotal n m a b:ℚ) ≤ n := by
  let f := fun i : ℕ => ((a*i+b:ℕ):ℚ)/m - (((a*i+b)/m:ℕ):ℚ)
  have rem (i : ℕ) : f i = ((a*i+b)%m:ℕ)/(m:ℚ) := by
    have eq : (m:ℚ)*(((a*i+b)/m:ℕ):ℚ)+(((a*i+b)%m:ℕ):ℚ) = ((a*i+b:ℕ):ℚ) := by exact_mod_cast Nat.div_add_mod (a*i+b) m
    simp only [Nat.cast_add,Nat.cast_mul] at eq
    dsimp only [f]
    field_simp [show (m:ℚ) ≠ 0 by exact_mod_cast hm.ne']
    linarith
  rw [smooth_sum,floorTotal,Nat.cast_sum,← Finset.sum_sub_distrib]
  change 0 ≤ ∑ i ∈ range n, f i ∧ _
  constructor
  · apply Finset.sum_nonneg; intro i _; rw [rem]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · calc
      (∑ i ∈ range n, f i) ≤ ∑ _i ∈ range n, (1:ℚ) := by
        apply Finset.sum_le_sum; intro i _; rw [rem]
        apply (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℚ))).2
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt (a*i+b) hm).le
      _ = _ := by simp

private theorem floor_step (n m a b : ℕ) (hm : 0<m) :
    let s := frame n m a b
    floorTotal n m a b = s.constant + floorTotal s.height s.slope m s.intercept := by
  dsimp only
  by_cases h : (frame n m a b).height=0
  · have exact := floorSum_correct n m a b hm
    rw [floorSum] at exact
    simp only [dif_pos h] at exact
    simp [h,floorTotal,exact]
  · have pos := slope_pos hm h
    rw [constant_eq,normalize n m a b hm,height_eq,slope_eq,intercept_eq]
    rw [←dual_rows n m (a%m) (b%m) hm (by simpa [slope_eq] using pos) (Nat.mod_lt b hm)]

/-- `original` stays fixed while Euclidean steps shorten `n`. The test
compares integers and computes no quotient of the input interval length. -/
def approximateFloor (original E n m a b : ℕ) (hm : 0<m) : Estimate :=
  if n*E ≤ original then ⟨smooth n m a b,9,1⟩ else
    let s := frame n m a b
    if hi : s.height=0 then ⟨s.constant,s.work+3,1⟩ else
      let t := approximateFloor original E s.height s.slope m s.intercept (slope_pos hm hi)
      ⟨s.constant+t.value,s.work+4+t.work,1+t.calls⟩
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

theorem approximateFloor_error (original E n m a b : ℕ) (hm : 0<m) (hE : 0<E) :
    let err := (approximateFloor original E n m a b hm).value - (floorTotal n m a b:ℚ)
    0≤err ∧ err ≤ (original:ℚ)/E := by
  dsimp only
  rw [approximateFloor]
  split
  · rename_i short
    have law := smooth_error n m a b hm
    exact ⟨law.1,law.2.trans ((le_div_iff₀ (by exact_mod_cast hE : 0 < (E:ℚ))).2 (by exact_mod_cast short))⟩
  · rw [floor_step n m a b hm,Nat.cast_add]
    dsimp only
    split
    · rename_i hi
      simp [hi,floorTotal,div_nonneg]
    · rename_i hi
      simpa only [add_sub_add_left_eq_sub] using approximateFloor_error original E (frame n m a b).height
        (frame n m a b).slope m (frame n m a b).intercept (slope_pos hm hi) hE
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

/-- Approximate one slope's number of threshold violations on `[lo,lo+n)`. -/
def estimateBad (lo n q a h E : ℕ) (hq : 0<q) : Estimate :=
  let intercept := a*lo
  let high := approximateFloor n E n q a (intercept+(q-h)) hq
  let low := approximateFloor n E n q a intercept hq
  ⟨high.value-low.value,high.work+low.work+4,high.calls+low.calls⟩

theorem estimateBad_error (lo n q a h E : ℕ) (hq : 0<q) (_hh : h≤q) (hE : 0<E) :
    |(estimateBad lo n q a h E hq).value-((countBad lo n q a h hq).value:ℚ)| ≤ 2*n/(E:ℚ) := by
  have high := approximateFloor_error n E n q a (a*lo+(q-h)) hq hE
  have low := approximateFloor_error n E n q a (a*lo) hq hE
  have mono : floorTotal n q a (a*lo) ≤ floorTotal n q a (a*lo+(q-h)) := by
    apply Finset.sum_le_sum; intro i _; apply Nat.div_le_div_right; omega
  simp only [countBad,floorSum_correct,Nat.cast_sub mono,estimateBad]
  have e : 0 ≤ (n:ℚ)/E := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [show 2*(n:ℚ)/E = 2*((n:ℚ)/E) by ring]
  exact abs_le.mpr ⟨by linarith only [high.1,low.2,e],by linarith only [high.2,low.1,e]⟩

end Multiflow.Algorithm.ArithmeticDivision
