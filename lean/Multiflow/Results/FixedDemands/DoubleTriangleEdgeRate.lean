import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing isolated vertices and attaching six stems changes the size
used by the metric solver to at most (3m+27). The nine-halves arithmetic
rate absorbs this change of scale and the quartic path-recovery work. -/
namespace Multiflow.DoubleClique.FixedTriangleRate

def units (N : ℕ) := N^4 * (N.sqrt+1) * (1+Nat.clog 2 N)^11

theorem fourth_le_units (N : ℕ) : N^4 ≤ units N :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < 1 + Nat.clog 2 N) 11))

theorem units_augmented (m : ℕ) :
    units (3*m+27) ≤ (32^4*6*6^11)*units (m+1) := by
  let t := m+1
  let N := 3*m+27
  have scale : N ≤ 32*t := by dsimp [N,t]; omega
  have logBound : Nat.clog 2 N ≤ 5 + Nat.clog 2 t := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    rw [pow_add]
    exact scale.trans (Nat.mul_le_mul_left 32 (Nat.le_pow_clog (by decide) t))
  have root : N.sqrt+1 ≤ 6*(t.sqrt+1) := by
    by_contra! h
    have bad : 6*(t.sqrt+1) ≤ N.sqrt := by omega
    have squares := Nat.pow_le_pow_left bad 2
    nlinarith only [squares, Nat.sqrt_le' N, Nat.lt_succ_sqrt' t, scale]
  have logs : (1+Nat.clog 2 N)^11 ≤ (6*(1+Nat.clog 2 t))^11 :=
    Nat.pow_le_pow_left (by omega) _
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left scale 4) root) logs
  exact bound.trans_eq (by simp only [units, ← show t = m+1 from rfl, mul_pow]; ring)

theorem with_recovery (m A C : ℕ) :
    A*(m+1)^4 + C*units (3*m+27) ≤ (A+C*(32^4*6*6^11))*units (m+1) := by
  calc
    _ ≤ A*units (m+1) + C*((32^4*6*6^11)*units (m+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (fourth_le_units _))
        (Nat.mul_le_mul_left _ (units_augmented _))
    _ = _ := by ring

theorem units_real (N : ℕ) (hn : 1 ≤ N) :
    (units N : ℝ) ≤ 2 * ((N:ℝ)^(9/2:ℝ) * (2+Real.logb 2 N)^11) := by
  have one : (1:ℝ) ≤ N := by exact_mod_cast hn
  have pos : (0:ℝ) < N := by linarith
  have logpos := Real.logb_nonneg (by norm_num : (1:ℝ)<2) one
  have ceil : (Nat.clog 2 N:ℝ) ≤ Real.logb 2 N+1 := by
    rw [←Real.natCeil_logb_natCast]
    exact (Nat.ceil_lt_add_one logpos).le
  have logs : (1+(Nat.clog 2 N:ℝ))^11 ≤ (2+Real.logb 2 N)^11 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have sqrt1 : 1 ≤ Real.sqrt (N:ℝ) := by simpa using Real.sqrt_le_sqrt one
  have root : (N.sqrt:ℝ)+1 ≤ 2*Real.sqrt N := by linarith [Real.nat_sqrt_le_real_sqrt (a:=N)]
  have power : (N:ℝ)^4*Real.sqrt N = (N:ℝ)^(9/2:ℝ) := by
    calc
      _ = (N:ℝ)^((4:ℕ):ℝ)*(N:ℝ)^(1/2:ℝ) := by rw [Real.rpow_natCast,Real.sqrt_eq_rpow]
      _ = _ := by rw [←Real.rpow_add pos]; norm_num
  have both := mul_le_mul (mul_le_mul_of_nonneg_left root (show (0:ℝ)≤(N:ℝ)^4 by positivity))
    logs (by positivity) (by positivity)
  unfold units
  push_cast
  rw [←power]
  exact both.trans_eq (by ring)

end Multiflow.DoubleClique.FixedTriangleRate
