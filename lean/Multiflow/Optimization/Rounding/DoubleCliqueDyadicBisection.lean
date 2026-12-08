import Multiflow.Complexity.Registers.DoubleCliqueBitRounding
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! Comparison bisection for resetting a coordinate in the barrier box.
Each step halves an interval width, adds it to the lower endpoint, and
compares the resulting midpoint with the coordinate. -/

namespace Multiflow.DoubleClique.BitRounding.Bisection

open Multiflow.AlgorithmArithmeticSparse

/-- A state consists of the lower endpoint and the width. -/
def step (x : ℚ) (b : ℚ × ℚ) : Work (ℚ × ℚ) :=
  (quotient b.2 2).bind fun half =>
    (plus b.1 half).bind fun mid =>
      ⟨(if mid ≤ x then mid else b.1, half), 1⟩

theorem step_value (x : ℚ) (b : ℚ × ℚ) :
    (step x b).value =
      (if b.1 + b.2 / 2 ≤ x then b.1 + b.2 / 2 else b.1, b.2 / 2) := rfl

theorem step_ops (x : ℚ) (b : ℚ × ℚ) : (step x b).ops = 3 := rfl

def run (x : ℚ) : ℕ → Work (ℚ × ℚ)
  | 0 => ⟨(0, 8), 0⟩
  | i + 1 => (run x i).bind (step x)

theorem run_ops (x : ℚ) (i : ℕ) : (run x i).ops = 3 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (run x i).ops + (step x (run x i).value).ops = _
    rw [ih, step_ops]
    omega

private def width (i : ℕ) : ℚ := 8 / (2 : ℚ)^i

private theorem width_succ (i : ℕ) : width (i + 1) = width i / 2 := by
  unfold width
  rw [pow_succ, div_div]

private def Cell (x : ℚ) (i j : ℕ) (b : ℚ × ℚ) : Prop :=
  b.1 = (j : ℚ) * width i ∧ b.2 = width i ∧
  0 ≤ b.1 ∧ b.1 ≤ x ∧ x < b.1 + b.2 ∧ b.1 + b.2 ≤ 8

private theorem step_cell (x : ℚ) (i j : ℕ) (b : ℚ × ℚ)
    (h : Cell x i j b) : ∃ t, Cell x (i+1) t (step x b).value := by
  obtain ⟨grid, wide, nn, lo, hi, box⟩ := h
  have hp : 0 < b.2 := by rw [wide]; unfold width; positivity
  by_cases he : b.1 + b.2 / 2 ≤ x
  · refine ⟨2*j+1, ?_⟩
    simp only [Cell, step_value, if_pos he, width_succ, Prod.fst, Prod.snd]
    refine ⟨?_, by rw [wide], by linarith, he, by linarith, by linarith⟩
    rw [grid, wide]
    push_cast
    ring
  · refine ⟨2*j, ?_⟩
    simp only [Cell, step_value, if_neg he, width_succ, Prod.fst, Prod.snd]
    refine ⟨?_, by rw [wide], nn, lo, lt_of_not_ge he, by linarith⟩
    rw [grid]
    push_cast
    ring

private theorem run_cell (x : ℚ) (hx : 0 ≤ x) (h8 : x < 8) (i : ℕ) :
    ∃ j, Cell x i j (run x i).value := by
  induction i with
  | zero => exact ⟨0, by simpa [Cell, run, width] using And.intro hx h8⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    exact step_cell x i j _ hj

/-- Three comparisons choose the integer part in [0,8); each additional
comparison determines one fractional digit. -/
def snap (k : ℕ) (x : ℚ) : Work ℚ :=
  let w := run x (k+3)
  ⟨w.value.1,w.ops⟩

theorem snap_ops (k : ℕ) (x : ℚ) : (snap k x).ops = 3 * (k+3) := run_ops x (k+3)

private theorem final_width (k : ℕ) : width (k+3) = 1/(scale k : ℚ) := by
  unfold width scale
  push_cast
  rw [pow_add]
  norm_num
  field_simp
  ring

theorem snap_eq_roundDown (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (h8 : x < 8) :
    (snap k x).value = roundDown k x := by
  obtain ⟨j, grid, wide, _, lo, hi, _⟩ := run_cell x hx h8 (k+3)
  rw [final_width] at grid wide
  have hd : (0 : ℚ) < scale k := by exact_mod_cast scale_pos k
  have idx : index k x = (j : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [grid] at lo
    rw [grid, wide] at hi
    rw [mul_one_div] at lo hi
    exact ⟨(div_le_iff₀ hd).mp lo, by
      apply (lt_div_iff₀ hd).mp
      rwa [add_div]⟩
  change (run x (k+3)).value.1 = _
  rw [grid, roundDown_eq_div, idx, Int.cast_natCast, mul_one_div]

/-- A grid value in the closed box [0,8] uses at most four more
numerator bits than the grid exponent. -/
def BoxBits (i : ℕ) (z : ℚ) : Prop :=
  z.num.natAbs.size ≤ i+4 ∧ z.den.size ≤ i+1

private theorem cell_bits (i j : ℕ) (z : ℚ) (eq : z = (j : ℚ) * width i)
    (nonneg : 0 ≤ z) (bound : z ≤ 8) : BoxBits i z := by
  have hd : (scale i : ℚ) ≠ 0 := by exact_mod_cast (scale_pos i).ne'
  have scaled : z * (scale i : ℚ) = ((8*j : ℕ) : ℚ) := by
    rw [eq]
    unfold width scale
    push_cast
    field_simp
    ring
  have idx : index i z = ((8*j : ℕ) : ℤ) := by
    unfold index
    rw [scaled, Int.floor_natCast]
  have fixed : roundDown i z = z := by
    rw [roundDown_eq_div, idx, Int.cast_natCast, div_eq_iff hd, scaled]
  have boxed : |z| ≤ (2 : ℚ)^3 := by
    rw [abs_of_nonneg nonneg]
    norm_num
    exact bound
  obtain ⟨hn, hd'⟩ := roundDown_bits i 3 z boxed
  rw [fixed] at hn hd'
  exact ⟨by omega, hd'⟩

/-- All rationals formed before and during a comparison are covered:
the lower endpoint, current width, halved width, and midpoint. The
coordinate being compared is an input and is never rescaled. -/
theorem intermediate_bits (x : ℚ) (hx : 0 ≤ x) (h8 : x < 8) (i : ℕ) :
    let b := (run x i).value
    BoxBits i b.1 ∧ BoxBits i b.2 ∧
    BoxBits (i+1) (b.2/2) ∧ BoxBits (i+1) (b.1+b.2/2) := by
  obtain ⟨j, grid, wide, nn, _, _, box⟩ := run_cell x hx h8 i
  have hp : 0 < (run x i).value.2 := by rw [wide]; unfold width; positivity
  refine ⟨cell_bits i j _ grid nn (by linarith), ?_, ?_, ?_⟩
  · exact cell_bits i 1 _ (by simpa using wide) hp.le (by linarith)
  · apply cell_bits (i+1) 1
    · simp [wide, width_succ]
    · linarith
    · linarith
  · apply cell_bits (i+1) (2*j+1)
    · rw [grid,wide,width_succ]
      push_cast
      ring
    · linarith
    · linarith

end Multiflow.DoubleClique.BitRounding.Bisection
