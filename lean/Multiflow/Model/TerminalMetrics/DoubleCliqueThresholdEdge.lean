import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPoint
import Multiflow.Complexity.Pricing.DoubleCliqueThresholdStep

/-! Diagonal coordinates for the four sites that can be selected on one pair of branches. -/
namespace Multiflow.DoubleClique.Threshold

open Island

variable {n m : ℕ}

private inductive Kind
  | center | left | right | midpoint

private def Kind.site (p : Point n m) : Kind → Site n m
  | .center => .center
  | .left => .left p.i
  | .right => .right p.j
  | .midpoint => .midpoint p.i p.j

private def Kind.u : Kind → ℝ
  | .center => 0
  | _ => 1

private def Kind.v : Kind → ℝ
  | .left => 1
  | .right => -1
  | _ => 0

/-- Express the first diagonal coordinate in the branch frame of the other point. -/
noncomputable def reframeU (p q : Point n m) (u v : ℝ) : ℝ :=
  if p.i = q.i then (if p.j = q.j then u else v)
  else if p.j = q.j then -v else -u

/-- Express the second diagonal coordinate in the same frame. -/
noncomputable def reframeV (p q : Point n m) (u v : ℝ) : ℝ :=
  if p.i = q.i then (if p.j = q.j then v else u)
  else if p.j = q.j then -u else -v

private theorem kind_distance (p q : Point n m) (a b : Kind) :
    (siteDist (a.site p) (b.site q) : ℝ) =
      |a.u - reframeU p q b.u b.v| + |a.v - reframeV p q b.u b.v| := by
  by_cases i : p.i = q.i <;> by_cases j : p.j = q.j <;> cases a <;> cases b <;>
    norm_num [Kind.site, Kind.u, Kind.v, siteDist, leftPrice, rightPrice, reframeU, reframeV,
      i, j, Ne.symm, eq_comm] at *

private noncomputable def kind (p : Point n m) (θ : ℝ) : Kind :=
  if θ ≤ p.x - p.y then .left
  else if θ ≤ p.y - p.x then .right
  else if θ ≤ p.x + p.y then .midpoint
  else .center

private theorem round_eq (p : Point n m) (θ : ℝ) : p.round θ = (kind p θ).site p := by
  unfold Point.round kind
  split_ifs <;> rfl

private theorem kind_step (p : Point n m) (θ : ℝ) (pos : 0 < θ) :
    (kind p θ).u = step (p.x + p.y) θ ∧ (kind p θ).v = step (p.x - p.y) θ := by
  have hx := p.hx
  have hy := p.hy
  unfold kind step
  split_ifs <;> norm_num [Kind.u, Kind.v] <;> linarith

/-- At each positive threshold the site distance is the sum of the two signed
diagonal cut distances. Reflecting either mismatched branch exchanges the cuts. -/
theorem Point.round_distance (p q : Point n m) (θ : ℝ) (pos : 0 < θ) :
    (siteDist (p.round θ) (q.round θ) : ℝ) =
      |step (p.x + p.y) θ - step (reframeU p q (q.x + q.y) (q.x - q.y)) θ| +
      |step (p.x - p.y) θ - step (reframeV p q (q.x + q.y) (q.x - q.y)) θ| := by
  rw [round_eq, round_eq, kind_distance, (kind_step p θ pos).1, (kind_step p θ pos).2,
    (kind_step q θ pos).1, (kind_step q θ pos).2]
  by_cases i : p.i = q.i <;> by_cases j : p.j = q.j <;>
    simp only [reframeU, reframeV, i, j, ↓reduceIte, step_neg _ _ pos]

/-- In diagonal coordinates the largest star distance becomes half an ℓ¹ distance. -/
theorem diagonal_gap (p q : Point n m) :
    |p.x + p.y - reframeU p q (q.x + q.y) (q.x - q.y)| +
      |p.x - p.y - reframeV p q (q.x + q.y) (q.x - q.y)| = 2 * p.gap q := by
  have h (a b : ℝ) : |a + b| + |a - b| = 2 * max |a| |b| := by
    simp only [abs, max_def]
    split_ifs <;> linarith
  by_cases i : p.i = q.i <;> by_cases j : p.j = q.j <;>
    simp only [reframeU, reframeV, Point.gap, branchDist, i, j, ↓reduceIte]
  · have g := h (p.x - q.x) (p.y - q.y)
    ring_nf at g ⊢
    exact g
  · have g := h (p.x - q.x) (p.y + q.y)
    rw [abs_of_nonneg (add_nonneg p.hy q.hy)] at g
    ring_nf at g ⊢
    exact g
  · have g := h (p.x + q.x) (p.y - q.y)
    rw [abs_of_nonneg (add_nonneg p.hx q.hx)] at g
    ring_nf at g ⊢
    exact g
  · have g := h (p.x + q.x) (p.y + q.y)
    rw [abs_of_nonneg (add_nonneg p.hx q.hx), abs_of_nonneg (add_nonneg p.hy q.hy)] at g
    ring_nf at g ⊢
    exact g

/-- Averaging over the common threshold recovers twice the original product
distance, in the doubled units of `siteDist`. Each vertex contributes two
breakpoints regardless of how many edges are incident to it. -/
theorem Law.edge {grid : Finset ℝ} (L : Law grid) (p q : Point n m)
    (pu : |p.x + p.y| = 0 ∨ |p.x + p.y| ∈ grid)
    (pv : |p.x - p.y| = 0 ∨ |p.x - p.y| ∈ grid)
    (qu : |q.x + q.y| = 0 ∨ |q.x + q.y| ∈ grid)
    (qv : |q.x - q.y| = 0 ∨ |q.x - q.y| ∈ grid) :
    (∑ t : (↑grid), L.weight t * (siteDist (p.round t.val) (q.round t.val) : ℝ)) =
      2 * p.gap q := by
  simp only [abs_eq_zero] at pu pv qu qv
  have qu' : reframeU p q (q.x + q.y) (q.x - q.y) = 0 ∨
      |reframeU p q (q.x + q.y) (q.x - q.y)| ∈ grid := by
    unfold reframeU
    split <;> split <;> first | assumption | simpa only [abs_neg, neg_eq_zero] using qu | simpa only [abs_neg, neg_eq_zero] using qv
  have qv' : reframeV p q (q.x + q.y) (q.x - q.y) = 0 ∨
      |reframeV p q (q.x + q.y) (q.x - q.y)| ∈ grid := by
    unfold reframeV
    split <;> split <;> first | assumption | simpa only [abs_neg, neg_eq_zero] using qu | simpa only [abs_neg, neg_eq_zero] using qv
  simp_rw [p.round_distance q _ (L.positive _), mul_add, Finset.sum_add_distrib]
  rw [L.abs_step _ _ pu qu', L.abs_step _ _ pv qv', diagonal_gap]

end Multiflow.DoubleClique.Threshold
