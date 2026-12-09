import Multiflow.Complexity.Pricing.DoubleCliqueThresholdStep
import Multiflow.Results.Unweighted.DoubleCliqueHiraiSquareDistance

/-! Finite common-threshold rounding on the full square of one red and one blue branch.
Both diagonal coordinates use the same signed, nondecreasing threshold map. -/
namespace Multiflow.DoubleClique.HiraiStar

noncomputable section

/-- The positive threshold at which the rounded coordinate can jump.
A zero breakpoint needs no atom in the finite threshold law. -/
def foldBreak (a : ℝ) : ℝ := if |a| ≤ 1 then |a| else 2 - |a|

@[simp] theorem foldBreak_neg (a : ℝ) : foldBreak (-a) = foldBreak a := by simp [foldBreak]

theorem foldBreak_bounds {a : ℝ} (ha : |a| ≤ 2) : 0 ≤ foldBreak a ∧ foldBreak a ≤ 1 := by
  unfold foldBreak
  split_ifs <;> constructor <;> linarith [abs_nonneg a]

/-- Reflect the signed threshold map in both ends of the interval [-1,1].
This gives a common rounding on [-2,2] with five possible integer levels. -/
def stair (a θ : ℝ) : ℝ :=
  if 1 < a then 2 - Threshold.step (2 - a) θ
  else if a < -1 then -2 + Threshold.step (2 + a) θ
  else Threshold.step a θ

theorem stair_neg (a θ : ℝ) (pos : 0 < θ) : stair (-a) θ = -stair a θ := by
  unfold stair
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, Threshold.step_neg a θ pos]
  split_ifs <;> linarith

private theorem step_bounds (a θ : ℝ) :
    -1 ≤ Threshold.step a θ ∧ Threshold.step a θ ≤ 1 := by
  unfold Threshold.step
  split_ifs <;> norm_num

theorem stair_mono {a b θ : ℝ} (hab : a ≤ b) (pos : 0 < θ) : stair a θ ≤ stair b θ := by
  unfold stair
  split_ifs <;> linarith [Threshold.step_mono (a := 2 - b) (b := 2 - a) (by linarith) pos,
    Threshold.step_mono (a := 2 + a) (b := 2 + b) (by linarith) pos,
    Threshold.step_mono hab pos, step_bounds a θ, step_bounds b θ,
    step_bounds (2 - b) θ, step_bounds (2 + a) θ]

variable {grid : Finset ℝ}

/-- Exact mean for a diagonal coordinate, including both reflected outer intervals. -/
theorem mean_stair (L : Threshold.Law grid) (a : ℝ) (ha : |a| ≤ 2)
    (h : foldBreak a = 0 ∨ foldBreak a ∈ grid) :
    (∑ t : (↑grid), L.weight t * stair a t.val) = a := by
  rw [abs_le] at ha
  by_cases plus : 1 < a
  · have hz : 0 ≤ 2 - a := by linarith
    have br : 2 - a = 0 ∨ |2 - a| ∈ grid := by
      simpa [foldBreak, abs_of_nonneg (by linarith : 0 ≤ a), not_le.mpr plus,
        abs_of_nonneg hz] using h
    simp only [stair, if_pos plus, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, L.total, L.mean _ br]
    linarith
  by_cases minus : a < -1
  · have hz : 0 ≤ 2 + a := by linarith
    have hn : ¬-a ≤ 1 := by linarith
    have br : 2 + a = 0 ∨ |2 + a| ∈ grid := by
      simpa [foldBreak, abs_of_nonpos (by linarith : a ≤ 0), hn,
        abs_of_nonneg hz] using h
    simp only [stair, if_neg plus, if_pos minus, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, L.total, L.mean _ br]
    linarith
  have inside : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have br : a = 0 ∨ |a| ∈ grid := by simpa [foldBreak, inside] using h
  simpa only [stair, if_neg plus, if_neg minus] using L.mean a br

/-- The common threshold represents each absolute diagonal displacement exactly. -/
theorem abs_stair (L : Threshold.Law grid) (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (ba : foldBreak a = 0 ∨ foldBreak a ∈ grid) (bb : foldBreak b = 0 ∨ foldBreak b ∈ grid) :
    (∑ t : (↑grid), L.weight t * |stair a t.val - stair b t.val|) = |a-b| := by
  rcases le_total b a with h | h
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (stair_mono h (L.positive _))),
      mul_sub, Finset.sum_sub_distrib]
    rw [mean_stair L a ha ba, mean_stair L b hb bb]
    exact (abs_of_nonneg (sub_nonneg.mpr h)).symm
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (stair_mono h (L.positive _))), neg_sub,
      mul_sub, Finset.sum_sub_distrib]
    rw [mean_stair L b hb bb, mean_stair L a ha ba, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- Round a point of the square to its centre, one of its two terminals,
its branch-pair midpoint, or its anticlique tip. -/
def roundKind (x y θ : ℝ) : Kind :=
  if θ ≤ x - y then .left
  else if θ ≤ y - x then .right
  else if x + y ≤ 1 then (if θ ≤ x + y then .midpoint else .center)
  else (if θ ≤ 2 - (x + y) then .midpoint else .tip)

private theorem stair_sum {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ 1) (uy : y ≤ 1) (pos : 0 < θ) :
    stair (x + y) θ =
      if x + y ≤ 1 then (if θ ≤ x + y then 1 else 0)
      else (if θ ≤ 2 - (x + y) then 1 else 2) := by
  unfold stair Threshold.step
  split_ifs <;> linarith

/-- The two doubled diagonal coordinates of the actual rounded node, with a
single shared threshold on both coordinates and on both halves of the square. -/
theorem roundKind_coordinates {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ 1) (uy : y ≤ 1) (pos : 0 < θ) :
    (roundKind x y θ).u = stair (x + y) θ ∧ (roundKind x y θ).v = stair (x - y) θ := by
  have v : stair (x - y) θ = Threshold.step (x - y) θ := by
    simp only [stair, if_neg (by linarith : ¬1 < x - y), if_neg (by linarith : ¬x - y < -1)]
  rw [stair_sum hx hy ux uy pos, v]
  unfold roundKind Threshold.step
  simp only [neg_sub]
  split_ifs <;> norm_num [Kind.u, Kind.v] <;> linarith

/-- At unit red height every possible label is in the red terminal's region.
The blue branch and its height can be arbitrary. -/
theorem round_left_region {n m : ℕ} (i : Fin n) (j : Fin m) {y θ : ℝ}
    (uy : y ≤ 1) (pos : 0 < θ) (one : θ ≤ 1) :
    HiraiRegions.region (.inl i) ((roundKind 1 y θ).node i j) := by
  unfold roundKind
  split_ifs <;> simp [Kind.node, HiraiRegions.region] <;> linarith

/-- At unit blue height every possible label is in the blue terminal's region. -/
theorem round_right_region {n m : ℕ} (i : Fin n) (j : Fin m) {x θ : ℝ}
    (ux : x ≤ 1) (pos : 0 < θ) (one : θ ≤ 1) :
    HiraiRegions.region (.inr j) ((roundKind x 1 θ).node i j) := by
  unfold roundKind
  split_ifs <;> simp [Kind.node, HiraiRegions.region] <;> linarith

end
end Multiflow.DoubleClique.HiraiStar
