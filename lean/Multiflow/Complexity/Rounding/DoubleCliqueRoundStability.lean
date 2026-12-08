import Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialization

/-! Stability of the pricing barrier under rounding after an exact Newton step.
The rounding error is measured by the sum of the squared relative changes in
the slacks at the unrounded point. -/

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier

open Multiflow.AlgorithmArithmeticSparse

variable {n m : ℕ}

private theorem round_slack_shift (c : Constraint d) (x p : Vec d) :
    slack c (Newton.shift x p) = slack c x + rowDot c.terms p := by
  simp only [slack, rowDot_eq, Newton.shift, Vector.getElem_ofFn, mul_add,
    Finset.sum_add_distrib]
  ring

/-- After changing the iterate by an error of local norm at most 1/32,
the squared Newton decrement at the new iterate is controlled by that at the
old iterate and by the squared norm of the error. The objective is unchanged. -/
theorem rounding_decrement (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q e : Vec (dim G)) (small : energy G x e ≤ 1/1024) :
    let x' := Newton.shift x e
    interior G x' ∧
      energy G x' (direction G x' q).value ≤
        (9/4) * energy G x (direction G x q).value + 2 * energy G x e := by
  let x' := Newton.shift x e
  have next : interior G x' := shift_interior G inter (lt_of_le_of_lt small (by norm_num))
  refine ⟨next, ?_⟩
  let z := (direction G x' q).value
  let a := relative G x' z
  let b := relative G x (direction G x q).value
  let t := relative G x e
  let u (j : RowIndex G) := (1 + t j) * b j - t j
  have rescale (j : RowIndex G) : relative G x z j = a j * (1 + t j) := by
    have hx : slack (row G j) x ≠ 0 := (inter _ (List.getElem_mem _)).ne'
    have hx' : slack (row G j) (Newton.shift x e) ≠ 0 := (next _ (List.getElem_mem _)).ne'
    rw [round_slack_shift] at hx'
    dsimp only [a, t, relative, x']
    rw [round_slack_shift]
    field_simp [hx, hx']
  have old := tested G inter q z
  have newton := tested G next q z
  change (∑ j : RowIndex G, relative G x z j * b j) = _ at old
  change (∑ j : RowIndex G, a j * a j) = -(pairing z q) + ∑ j : RowIndex G, a j at newton
  have term (j : RowIndex G) :
      a j * u j = relative G x z j * b j - relative G x z j + a j := by
    rw [rescale]
    dsimp only [u]
    ring
  have ident : (∑ j : RowIndex G, (a j)^2) = ∑ j : RowIndex G, a j * u j := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, sq]
    linarith
  have projection : (∑ j : RowIndex G, (a j)^2) ≤ ∑ j : RowIndex G, (u j)^2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a u
    rw [← ident] at cs
    have nonneg : 0 ≤ ∑ j : RowIndex G, (a j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases nonneg.eq_or_lt with zero | pos
    · rw [← zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [pow_two] at cs
      exact le_of_mul_le_mul_left cs pos
  have termBound (j : RowIndex G) :
      (u j)^2 ≤ (9/4) * (b j)^2 + 2 * (t j)^2 := by
    have single : (t j)^2 ≤ energy G x e :=
      Finset.single_le_sum (f := fun i => (t i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hsq : (t j)^2 ≤ (1/32 : ℚ)^2 := by norm_num; exact single.trans small
    have h := abs_le.mp ((sq_le_sq₀ (abs_nonneg (t j)) (by norm_num : (0:ℚ) ≤ 1/32)).mp
      (by simpa only [sq_abs] using hsq))
    have hcoef : 2 * (1 + t j)^2 ≤ (9/4 : ℚ) := by nlinarith [hsq, h.2]
    have hb := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (b j))
    dsimp only [u]
    nlinarith [sq_nonneg ((1 + t j) * b j + t j)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => termBound j)
  exact projection.trans (by simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, energy, b, t]
    using hsum)

private theorem rowDot_abs_of_coordinate_bound {d : ℕ} (s : Terms d) (e : Vec d)
    {ε : ℚ} (bound : ∀ i : Fin d, |e[i.val]| ≤ ε) :
    |rowDot s e| ≤ (s.length : ℚ) * ε := by
  induction s with
  | nil => simp [rowDot]
  | cons a s ih =>
    have entry : |scalar a.2 * e[a.1.val]| ≤ ε := by
      cases sign : a.2 <;> simpa [scalar, sign] using bound a.1
    change |scalar a.2 * e[a.1.val] + rowDot s e| ≤ _
    calc
      _ ≤ |scalar a.2 * e[a.1.val]| + |rowDot s e| := abs_add_le _ _
      _ ≤ ε + (s.length : ℚ) * ε := add_le_add entry ih
      _ = _ := by simp [add_mul, add_comm]

/-- A coordinate error at most ε produces a row error at most 3ε in the
physical pricing LP. If B bounds the reciprocal slacks, summing the squared
relative errors over the actual list of inequalities gives the local norm. -/
theorem rounding_energy_of_coordinates (G : Network n m) {x : Vec (dim G)}
    (inter : interior G x) (e : Vec (dim G)) {ε B : ℚ} (ε0 : 0 ≤ ε)
    (hcoord : ∀ i : Fin (dim G), |e[i.val]| ≤ ε)
    (hslack : ∀ j : RowIndex G, 1 ≤ B * slack (row G j) x) :
    energy G x e ≤ ((rows G).length : ℚ) * (3 * ε * B)^2 := by
  have point (j : RowIndex G) : (relative G x e j)^2 ≤ (3 * ε * B)^2 := by
    have pos := inter (row G j) (List.getElem_mem _)
    have width : (((row G j).terms.length : ℕ) : ℚ) ≤ 3 := by
      exact_mod_cast row_width G (row G j) (List.getElem_mem _)
    have absrow := (rowDot_abs_of_coordinate_bound (row G j).terms e hcoord).trans
      (mul_le_mul_of_nonneg_right width ε0)
    have rescale := mul_le_mul_of_nonneg_left (hslack j) (by positivity : 0 ≤ 3 * ε)
    have bound : |relative G x e j| ≤ 3 * ε * B := by
      unfold relative
      rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
      calc
        _ ≤ 3 * ε := absrow
        _ ≤ 3 * ε * (B * slack (row G j) x) := by simpa using rescale
        _ = _ := by ring
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (relative G x e j)) ((abs_nonneg _).trans bound)).2 bound
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  simpa [energy, RowIndex] using sum

/-- Any direction with squared decrement at most 3/40 can be followed by a
rounding error of local norm at most 1/32, measured *after* the full step. -/
theorem rounded_newton_step (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (temp : energy G x (direction G x q).value ≤ 3/40)
    (e : Vec (dim G)) :
    let y := Newton.shift x (direction G x q).value
    energy G y e ≤ 1/1024 →
      interior G (Newton.shift y e) ∧
      energy G (Newton.shift y e) (direction G (Newton.shift y e) q).value ≤ 1/64 := by
  let y := Newton.shift x (direction G x q).value
  dsimp only
  intro small
  have exactStep := full_step_contraction G inter q (lt_of_le_of_lt temp (by norm_num))
  have ep : 0 ≤ energy G x (direction G x q).value := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have contract : energy G y (direction G y q).value ≤ (3/40 : ℚ)^2 :=
    exactStep.2.trans ((sq_le_sq₀ ep (by norm_num)).2 temp)
  have done := rounding_decrement G exactStep.1 q e small
  exact ⟨done.1, by linarith [done.2]⟩

/-- The exact short step leaves enough margin in the decrement to admit a
rounding error with squared local norm at most 1/1024 while retaining the
same 1/64 centering invariant and the same objective update. -/
theorem rounded_short_step (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (center : energy G x (direction G x q).value ≤ 1/64)
    (t : ℚ) (lo : -(1/8) ≤ t) (hi : t ≤ 1/8)
    (rate : t^2 * (rows G).length ≤ 1/64) (e : Vec (dim G)) :
    let q' := Newton.scale (1+t) q
    let p := (direction G x q').value
    let y := Newton.shift x p
    energy G y e ≤ 1/1024 →
      interior G (Newton.shift y e) ∧
      energy G (Newton.shift y e) (direction G (Newton.shift y e) q').value ≤ 1/64 := by
  let q' := Newton.scale (1+t) q
  let p := (direction G x q').value
  let y := Newton.shift x p
  dsimp only
  intro small
  have param := parameter_bound G inter q t
  have coeff : 2*(1+t)^2 ≤ (2*(9/8)^2 : ℚ) := by
    nlinarith [mul_nonneg (show 0 ≤ 1/8-t by linarith) (show 0 ≤ 1/8+t+2 by linarith)]
  have eold : 0 ≤ energy G x (direction G x q).value := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have temp : energy G x p ≤ 3/40 := by
    dsimp only [p, q']
    linarith [mul_le_mul coeff center eold (by norm_num : (0:ℚ) ≤ 2*(9/8)^2)]
  exact rounded_newton_step G inter q' temp e small

/-- The one-time switch from the cooled auxiliary objective to the actual
pricing objective also leaves room to round the resulting coordinates. -/
theorem rounded_recenter_scaled (G : Network n m) {x q p : Vec (dim G)}
    (inter : interior G x) (old : energy G x (direction G x q).value ≤ 1/64)
    (qsmall : Newton.Schedule.squared q ≤ 1/65536)
    (psmall : Newton.Schedule.squared p ≤ 1/65536) (e : Vec (dim G)) :
    let y := (recenter G x p).value
    energy G y e ≤ 1/1024 →
      interior G (Newton.shift y e) ∧
      energy G (Newton.shift y e) (direction G (Newton.shift y e) p).value ≤ 1/64 := by
  have close : Newton.Schedule.squared (Newton.difference q p) ≤ 1/16384 := by
    linarith only [Newton.Schedule.squared_sub q p, qsmall, psmall]
  have temp : energy G x (direction G x p).value ≤ 3/40 := by
    linarith only [old, close, change_bound G inter q p]
  exact rounded_newton_step G inter p temp e

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier
