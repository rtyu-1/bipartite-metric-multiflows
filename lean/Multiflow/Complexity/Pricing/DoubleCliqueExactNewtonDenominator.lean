import Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialization
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-! Arithmetic obstruction for the exact barrier iteration in sparse pricing.
For three terminals of each color, a single edge between opposite pinned
terminals has slacks x, 8-x and five copies of each of x-1 and x+1.
This file proves a denominator lower bound for this scalar barrier, and
the doubly exponential decrement bound for the implemented zero-objective
iteration. -/

namespace Multiflow.DoubleClique.ExactNewtonDenominator

private def cubic {R : Type*} [Ring R] (a b : R) : R :=
  6*a^3 - 44*a^2*b - a*b^2 + 4*b^3

private theorem residue_test :
    ∀ a b : ZMod 11, cubic a b = 0 → a = 0 ∧ b = 0 := by decide

private theorem cubic_ne_zero (a b : ℤ) (cop : IsCoprime a b) : cubic a b ≠ 0 := by
  intro zero
  have z := congrArg (Int.castRingHom (ZMod 11)) zero
  simp only [cubic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at z
  obtain ⟨ha, hb⟩ := residue_test _ _ z
  obtain ⟨u,v,eq⟩ := cop
  have one := congrArg (Int.castRingHom (ZMod 11)) eq
  simp only [map_add,map_mul,map_one] at one
  change (a : ZMod 11) = 0 at ha
  change (b : ZMod 11) = 0 at hb
  simp [ha,hb] at one
  exact (by decide : (0 : ZMod 11) ≠ 1) one

/-- The numerator of the barrier derivative cannot vanish at a rational
point. Clearing denominators gives a nonzero integer, hence magnitude at
least one. -/
theorem cubic_separation (x : ℚ) :
    1 ≤ |cubic x 1| * (x.den : ℚ)^3 := by
  have cop : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  have nz := cubic_ne_zero x.num (x.den : ℤ) cop
  have one : (1 : ℤ) ≤ |cubic x.num (x.den : ℤ)| := by
    have pos : 0 < |cubic x.num (x.den : ℤ)| := abs_pos.mpr nz
    omega
  have cast_one : (1 : ℚ) ≤ |cubic (x.num : ℚ) (x.den : ℚ)| := by
    unfold cubic at one ⊢
    exact_mod_cast one
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have xd : x * x.den = x.num := (eq_div_iff hd.ne').mp x.num_div_den.symm
  have prod : cubic (x.num : ℚ) (x.den : ℚ) = cubic x 1 * (x.den : ℚ)^3 := by
    rw [←xd]
    unfold cubic
    ring
  simpa [prod,abs_mul,abs_of_pos hd] using cast_one

/-- The sum of the signed reciprocals of the twelve slacks. -/
def score (x : ℚ) := 1/x - 1/(8-x) + 5/(x-1) + 5/(x+1)

/-- The scalar Hessian of the edge barrier. -/
def curvature (x : ℚ) := 1/x^2 + 1/(8-x)^2 + 5/(x-1)^2 + 5/(x+1)^2

private def common (x : ℚ) := x*(8-x)*(x-1)*(x+1)

private theorem score_mul (x : ℚ) (lo : 1 < x) (hi : x < 8) :
    score x * common x = -2*cubic x 1 := by
  have hx : x ≠ 0 := by linarith
  have hu : 8-x ≠ 0 := by linarith
  have hl : x-1 ≠ 0 := by linarith
  have hp : x+1 ≠ 0 := by linarith
  unfold score common cubic
  field_simp
  ring

private theorem small_triple {a b c : ℚ}
    (a0 : 0 ≤ a) (a1 : a ≤ 9) (b0 : 0 ≤ b) (b1 : b ≤ 9)
    (c0 : 0 ≤ c) (c1 : c ≤ 9) : (a*b*c)^2 ≤ 9^6 := by
  have ab := mul_le_mul a1 b1 b0 (by norm_num : (0:ℚ) ≤ 9)
  have abc := mul_le_mul ab c1 c0 (by norm_num : (0:ℚ) ≤ 9*9)
  calc (a*b*c)^2 ≤ (9*9*9)^2 := pow_le_pow_left₀ (by positivity) abc 2
       _ = _ := by norm_num

private theorem curvature_bound (x : ℚ) (lo : 1 < x) (hi : x < 8) :
    curvature x * (common x)^2 ≤ 12*9^6 := by
  have hx : 0 < x := by linarith
  have hu : 0 < 8-x := by linarith
  have hl : 0 < x-1 := by linarith
  have hp : 0 < x+1 := by linarith
  have xs : x ≤ 9 := by linarith
  have us : 8-x ≤ 9 := by linarith
  have ls : x-1 ≤ 9 := by linarith
  have ps : x+1 ≤ 9 := by linarith
  have ident : curvature x*(common x)^2 =
      ((8-x)*(x-1)*(x+1))^2 + (x*(x-1)*(x+1))^2 +
      5*(x*(8-x)*(x+1))^2 + 5*(x*(8-x)*(x-1))^2 := by
    unfold curvature common
    field_simp [hx.ne',hu.ne',hl.ne',hp.ne']
    ring
  rw [ident]
  linarith only [small_triple hu.le us hl.le ls hp.le ps,
    small_triple hx.le xs hl.le ls hp.le ps, small_triple hx.le xs hu.le us hp.le ps,
    small_triple hx.le xs hu.le us hl.le ls]

/-- A rational edge length cannot be very close to the barrier center
without acquiring a correspondingly large reduced denominator. -/
theorem scalar_decrement_lower (x : ℚ) (lo : 1 < x) (hi : x < 8) :
    4 ≤ (12*9^6 : ℚ) * (x.den : ℚ)^6 * ((score x)^2 / curvature x) := by
  have hc : 0 < curvature x := by
    have hx : 0 < x := by linarith
    unfold curvature
    positivity
  have hs := score_mul x lo hi
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have sep := cubic_separation x
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) sep 2
  rw [one_pow,mul_pow,sq_abs] at sq
  have a : 4 ≤ ((score x)^2 * (x.den : ℚ)^6) * (common x)^2 := by
    have eq : ((score x)^2 * (x.den : ℚ)^6) * (common x)^2 =
        4 * ((cubic x 1)^2 * ((x.den : ℚ)^3)^2) := by
      calc _ = (score x * common x)^2 * ((x.den : ℚ)^3)^2 := by ring
           _ = _ := by rw [hs]; ring
    rw [eq]
    linarith
  have upper := mul_le_mul_of_nonneg_left (curvature_bound x lo hi)
    (show 0 ≤ ((score x)^2 * (x.den : ℚ)^6) by positivity)
  have lower := mul_le_mul_of_nonneg_right a hc.le
  calc
    4 = 4 * curvature x / curvature x := by field_simp
    _ ≤ ((12*9^6 : ℚ) * (x.den : ℚ)^6 * (score x)^2) / curvature x := by
      apply div_le_div_of_nonneg_right _ hc.le
      linarith only [lower,upper]
    _ = _ := by ring

/-- After `i` exact zero-objective Newton steps from the standard central
neighborhood, the scalar decrement bound forces exponentially many bits.
The four-bit constant only absorbs the bounded slack products. -/
theorem denominator_bits (x : ℚ) (lo : 1 < x) (hi : x < 8) (i : ℕ)
    (small : (score x)^2 / curvature x ≤ (1/64 : ℚ)^(2^i)) :
    2^i < x.den.size + 4 := by
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have lower := scalar_decrement_lower x lo hi
  have together := lower.trans (mul_le_mul_of_nonneg_left small
    (show 0 ≤ (12*9^6 : ℚ) * (x.den : ℚ)^6 by positivity))
  rw [div_pow,one_pow,←div_eq_mul_one_div] at together
  have h64 : (0:ℚ) < 64^(2^i) := by positivity
  have prod := (le_div_iff₀ h64).mp together
  have powers : ((2:ℚ)^(2^i))^6 = 64^(2^i) := by
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have sixth : ((2:ℚ)^(2^i))^6 ≤ (16*(x.den:ℚ))^6 := by
    rw [powers,mul_pow]
    nlinarith only [prod, pow_nonneg hd.le 6]
  have height : (2:ℚ)^(2^i) ≤ 16*(x.den:ℚ) := by
    by_contra! bad
    exact (not_lt_of_ge sixth) (pow_lt_pow_left₀ bad (by positivity) (by decide))
  have natHeight : (2:ℕ)^(2^i) ≤ 16*x.den := by exact_mod_cast height
  by_contra! bad
  have upper := Nat.pow_le_pow_right (by decide : 0<2) bad
  rw [pow_add] at upper
  have h := Nat.lt_size_self x.den
  omega

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing.SparseNewton
open OptimizedPricing.SparseNewton.Barrier

/-- With zero objective the implemented phase repeatedly squares the bound
on its squared Newton decrement, whatever positive parameter it scales. -/
theorem exact_zero_run {p q : ℕ} (G : Network p q) (r : ℚ)
    (x : Vec (dim G)) (start : Schedule.Centered G (x, Vector.replicate _ 0)) (i : ℕ) :
    let s := (Schedule.run G r (x, Vector.replicate _ 0) i).value
    s.2 = Vector.replicate _ 0 ∧ interior G s.1 ∧
      energy G s.1 (direction G s.1 s.2).value ≤ (1/64 : ℚ)^(2^i) := by
  induction i with
  | zero => exact ⟨rfl,start.1,by simpa [Schedule.run] using start.2⟩
  | succ i ih =>
    let st := (Schedule.run G r (x,Vector.replicate _ 0) i).value
    obtain ⟨z, old, bound⟩ := ih
    have scaled : Newton.scale r st.2 = st.2 := by
      change st.2 = _ at z
      rw [z]
      ext j hj
      simp [Newton.scale]
    have tiny : energy G st.1 (direction G st.1 st.2).value < 1 := by
      apply lt_of_le_of_lt bound
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    obtain ⟨feas, con⟩ := full_step_contraction G old st.2 tiny
    have nn : 0 ≤ energy G st.1 (direction G st.1 st.2).value :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have next := con.trans (pow_le_pow_left₀ nn bound 2)
    let q' := Newton.scale r st.2
    let y := Newton.shift st.1 (direction G st.1 q').value
    change q' = _ ∧ interior G y ∧ energy G y (direction G y q').value ≤ _
    dsimp only [y,q']
    rw [scaled]
    refine ⟨z,feas,?_⟩
    rw [pow_succ (2:ℕ) i, pow_mul]
    exact next

end Multiflow.DoubleClique.ExactNewtonDenominator
