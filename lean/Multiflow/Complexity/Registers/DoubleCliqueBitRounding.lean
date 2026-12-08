import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rounding a rational coordinate to a common dyadic grid. The error estimate
and the bounds on its reduced numerator and denominator apply to the same
computed value, independently of the incoming denominator. -/

namespace Multiflow.DoubleClique.BitRounding

open scoped BigOperators

/-- There are this many grid intervals in one unit. -/
def scale (k : ℕ) : ℕ := 2 ^ k

theorem scale_pos (k : ℕ) : 0 < scale k := Nat.pow_pos (by decide : 0 < 2)

/-- Index of the grid point at or immediately below the coordinate. -/
def index (k : ℕ) (x : ℚ) : ℤ := ⌊x * (scale k : ℚ)⌋

def roundDown (k : ℕ) (x : ℚ) : ℚ := Rat.divInt (index k x) (scale k : ℤ)

theorem roundDown_eq_div (k : ℕ) (x : ℚ) :
    roundDown k x = (index k x : ℚ) / (scale k : ℚ) := by
  simp [roundDown, Rat.divInt_eq_div]

theorem roundDown_error (k : ℕ) (x : ℚ) :
    0 ≤ x - roundDown k x ∧ x - roundDown k x < 1 / (scale k : ℚ) := by
  have hd : (0 : ℚ) < scale k := by exact_mod_cast scale_pos k
  have hlo : (index k x : ℚ) ≤ x * (scale k : ℚ) := Int.floor_le _
  have hhi : x * (scale k : ℚ) < (index k x : ℚ) + 1 := Int.lt_floor_add_one _
  rw [roundDown_eq_div]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hd).2 hlo)
  · apply (lt_div_iff₀ hd).2
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith

theorem roundDown_den_dvd (k : ℕ) (x : ℚ) : (roundDown k x).den ∣ scale k :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

theorem roundDown_den_le (k : ℕ) (x : ℚ) : (roundDown k x).den ≤ scale k :=
  Nat.le_of_dvd (scale_pos k) (roundDown_den_dvd k x)

/-- Multiplying by the grid scale is the rational operation used to compute
the index. Before cancellation this multiplication changes only the numerator. -/
private theorem scaled_eq_divInt (k : ℕ) (x : ℚ) :
    x * (scale k : ℚ) = Rat.divInt (x.num * (scale k : ℤ)) (x.den : ℤ) := by
  calc
    _ = ((x.num : ℚ) / (x.den : ℚ)) * (scale k : ℚ) := by rw [Rat.num_div_den]
    _ = _ := by
      rw [Rat.divInt_eq_div]
      push_cast
      ring

private theorem divInt_num_natAbs_le (z : ℤ) (d : ℕ) (hd : 0 < d) :
    (Rat.divInt z (d : ℤ)).num.natAbs ≤ z.natAbs := by
  by_cases hz : z = 0
  · simp [hz]
  · have h : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ h) hz

theorem scaled_fraction_bounds (k : ℕ) (x : ℚ) :
    (x * (scale k : ℚ)).num.natAbs ≤ x.num.natAbs * scale k ∧
      (x * (scale k : ℚ)).den ∣ x.den := by
  rw [scaled_eq_divInt]
  refine ⟨?_, Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)⟩
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
    divInt_num_natAbs_le (x.num * (scale k : ℤ)) x.den x.den_pos

/-- The transient rational passed to the integer floor has at most `k`
extra numerator bits. The denominator cannot increase. -/
theorem scaled_fraction_bits (k U V : ℕ) (x : ℚ) (hn : x.num.natAbs ≤ 2 ^ U)
    (hd : x.den ≤ 2 ^ V) :
    (x * (scale k : ℚ)).num.natAbs.size ≤ U + k + 1 ∧
      (x * (scale k : ℚ)).den.size ≤ V + 1 := by
  obtain ⟨num, den⟩ := scaled_fraction_bounds k x
  have nbound := num.trans (Nat.mul_le_mul_right (scale k) hn)
  change (x * (scale k : ℚ)).num.natAbs ≤ 2 ^ U * 2 ^ k at nbound
  rw [← pow_add] at nbound
  have dbound := (Nat.le_of_dvd x.den_pos den).trans hd
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size nbound,
    by simpa only [Nat.size_pow] using Nat.size_le_size dbound⟩

/-- An integral box endpoint is itself a grid point, including on the
negative side. Consequently no extra grid interval is needed in the box. -/
theorem index_natAbs_le (k M : ℕ) (x : ℚ) (hx : |x| ≤ (M : ℚ)) :
    (index k x).natAbs ≤ M * scale k := by
  have hd : (0 : ℚ) < scale k := by exact_mod_cast scale_pos k
  have hlo : -((M * scale k : ℕ) : ℤ) ≤ index k x := by
    apply Int.le_floor.mpr
    push_cast
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hd.le
  have hhi : index k x ≤ ((M * scale k : ℕ) : ℤ) := by
    have h : (index k x : ℚ) ≤ ((M * scale k : ℕ) : ℚ) := by
      rw [Nat.cast_mul]
      exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hd.le)
    exact_mod_cast h
  have habs := abs_le.mpr ⟨hlo, hhi⟩
  rw [← Int.natCast_natAbs] at habs
  exact_mod_cast habs

/-- The numerator after cancellation is no larger in magnitude than the
integer grid index. This includes a coordinate that rounds to zero. -/
theorem roundDown_num_le (k M : ℕ) (x : ℚ) (hx : |x| ≤ (M : ℚ)) :
    (roundDown k x).num.natAbs ≤ M * scale k := by
  exact (divInt_num_natAbs_le (index k x) (scale k) (scale_pos k)).trans (index_natAbs_le k M x hx)

/-- Bit lengths of the reduced numerator magnitude and denominator. A sign
can be encoded separately in one additional bit. -/
theorem roundDown_bits (k B : ℕ) (x : ℚ) (hx : |x| ≤ (2 : ℚ) ^ B) :
    (roundDown k x).num.natAbs.size ≤ B + k + 1 ∧
      (roundDown k x).den.size ≤ k + 1 := by
  have hbox : |x| ≤ ((2 ^ B : ℕ) : ℚ) := by exact_mod_cast hx
  have hn := roundDown_num_le k (2 ^ B) x hbox
  change (roundDown k x).num.natAbs ≤ 2 ^ B * 2 ^ k at hn
  rw [← pow_add] at hn
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size hn,
    by simpa only [scale, Nat.size_pow] using Nat.size_le_size (roundDown_den_le k x)⟩

/-- For any positive rational tolerance, its denominator's bit length already
gives a grid finer than that tolerance, even when the numerator equals one. -/
theorem mesh_lt_tolerance (tol : ℚ) (ht : 0 < tol) :
    1 / (scale tol.den.size : ℚ) < tol := by
  have hden : (0 : ℚ) < tol.den := by exact_mod_cast tol.den_pos
  have hgrid : (tol.den : ℚ) < scale tol.den.size := by
    exact_mod_cast Nat.lt_size_self tol.den
  have hnum : (1 : ℚ) ≤ tol.num := by
    have h : (1 : ℤ) ≤ tol.num := Rat.num_pos.mpr ht
    exact_mod_cast h
  calc
    (1 : ℚ) / scale tol.den.size < 1 / (tol.den : ℚ) :=
      one_div_lt_one_div_of_lt hden hgrid
    _ ≤ (tol.num : ℚ) / (tol.den : ℚ) := div_le_div_of_nonneg_right hnum hden.le
    _ = tol := Rat.num_div_den tol

/-- Uniform coordinate rounding changes any single linear constraint by at
most its row's absolute coefficient sum times the mesh width. -/
theorem row_error_le {ι : Type*} (s : Finset ι) (a x : ι → ℚ) (k : ℕ) :
    |∑ i ∈ s, a i * (x i - roundDown k (x i))| ≤
      (∑ i ∈ s, |a i|) * (1 / (scale k : ℚ)) := by
  calc
    _ ≤ ∑ i ∈ s, |a i * (x i - roundDown k (x i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |a i| * (1 / (scale k : ℚ)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hlo, hhi⟩ := roundDown_error k (x i)
      rw [abs_mul, abs_of_nonneg hlo]
      exact mul_le_mul_of_nonneg_left hhi.le (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- If the row's coefficient sum is at most `2^B` and its slack is at
least `2^(-S)`, then `B+S+r` grid bits limit the change to a fraction
`2^(-r)` of that slack. The same precision works simultaneously for all
rows satisfying those two bounds. -/
theorem row_error_le_slack_fraction {ι : Type*} (s : Finset ι) (a x : ι → ℚ)
    (B S r : ℕ) (slack : ℚ) (hrow : (∑ i ∈ s, |a i|) ≤ (2 : ℚ) ^ B)
    (hslack : 1 / (2 : ℚ) ^ S ≤ slack) :
    |∑ i ∈ s, a i * (x i - roundDown (B + S + r) (x i))| ≤ slack / (2 : ℚ) ^ r := by
  calc
    _ ≤ _ := row_error_le s a x (B + S + r)
    _ ≤ (2 : ℚ) ^ B * (1 / (scale (B + S + r) : ℚ)) := by
      apply mul_le_mul_of_nonneg_right hrow
      positivity
    _ = (1 / (2 : ℚ) ^ S) / (2 : ℚ) ^ r := by
      simp only [scale, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hslack (by positivity)

/-- A strictly feasible point remains feasible after rounding whenever the
row error allowance is smaller than its current slack. -/
theorem roundDown_row_feasible {ι : Type*} (s : Finset ι) (a x : ι → ℚ) (b : ℚ) (k : ℕ)
    (hslack : (∑ i ∈ s, |a i|) * (1 / (scale k : ℚ)) <
      b - ∑ i ∈ s, a i * x i) :
    (∑ i ∈ s, a i * roundDown k (x i)) < b := by
  have hlo := (abs_le.mp (row_error_le s a x k)).1
  simp only [mul_sub, Finset.sum_sub_distrib] at hlo
  linarith

end Multiflow.DoubleClique.BitRounding
