import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdLaw
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The common finite threshold represents the absolute displacement
of any two signed coordinates whose magnitudes are breakpoints. -/
namespace Multiflow.DoubleClique.Threshold
noncomputable section
open Finset

def step (a θ : ℝ) : ℝ := if θ≤a then 1 else if θ≤ -a then -1 else 0

theorem step_mono {a b θ : ℝ} (ab : a≤b) (_pos : 0<θ) : step a θ≤step b θ := by
  unfold step
  split_ifs <;> linarith

theorem step_neg (a θ : ℝ) (pos : 0<θ) : step (-a) θ= -step a θ := by
  unfold step
  split_ifs <;> linarith

namespace Law
variable {grid : Finset ℝ} (L : Law grid)

private theorem mean_nonneg (a : ℝ) (ha : 0≤a) (breakpoint : a=0 ∨ a∈grid) :
    (∑ t : (↑grid), L.weight t * step a t.val)=a := by
  have row (t : (↑grid)) : L.weight t * step a t.val = if t.val≤a then L.weight t else 0 := by
    have off : ¬t.val ≤ -a := by linarith only [L.positive t,ha]
    by_cases hit : t.val≤a <;> simp [step,hit,off]
  simp_rw [row]
  rcases breakpoint with rfl|h
  · simp [not_le.mpr (L.positive _)]
  · exact L.cdf a h

theorem mean (a : ℝ) (breakpoint : a=0 ∨ |a|∈grid) :
    (∑ t : (↑grid), L.weight t * step a t.val)=a := by
  rcases le_total 0 a with pos|neg
  · apply L.mean_nonneg a pos
    simpa [abs_of_nonneg pos] using breakpoint
  · have negBreak : -a=0 ∨ -a∈grid := by simpa [abs_of_nonpos neg] using breakpoint
    have h := L.mean_nonneg (-a) (neg_nonneg.mpr neg) negBreak
    simp_rw [step_neg a _ (L.positive _),mul_neg,Finset.sum_neg_distrib] at h
    linarith

theorem abs_step (a b : ℝ) (ha : a=0 ∨ |a|∈grid) (hb : b=0 ∨ |b|∈grid) :
    (∑ t : (↑grid), L.weight t * |step a t.val - step b t.val|)=|a-b| := by
  rcases le_total b a with le|le
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (step_mono le (L.positive _))),mul_sub,Finset.sum_sub_distrib]
    rw [L.mean a ha,L.mean b hb,abs_of_nonneg (sub_nonneg.mpr le)]
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (step_mono le (L.positive _))),neg_sub,mul_sub,Finset.sum_sub_distrib]
    rw [L.mean a ha,L.mean b hb,abs_of_nonpos (sub_nonpos.mpr le),neg_sub]

end Law
end
end Multiflow.DoubleClique.Threshold
