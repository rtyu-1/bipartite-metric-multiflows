import Multiflow.Optimization.Rounding.DoubleCliqueDyadicBisection
import Multiflow.Complexity.Rounding.DoubleCliqueRoundStability

/-! An explicit mesh for the sparse pricing barrier. Its precision depends on
the current objective and the row count, independently of the incoming point's
denominators. The fixed strictly feasible point bounds all reciprocal slacks. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier
open Multiflow.AlgorithmArithmeticSparse
open Multiflow.DoubleClique.BitRounding (roundDown)
variable {n m : ℕ}

def numeratorMass {d : ℕ} (q : Vec d) : ℕ := ∑ i : Fin d, q[i.val].num.natAbs

def inverseSlackBudget (G : Network n m) (q : Vec (dim G)) : ℕ :=
  8 * numeratorMass q + 3 * (rows G).length + 1

def precisionUpper (G : Network n m) (q : Vec (dim G)) : ℕ :=
  (96 * ((rows G).length + 1) * inverseSlackBudget G q).size

def snapError (G : Network n m) (q x : Vec (dim G)) : Vec (dim G) :=
  Vector.ofFn fun i => roundDown (precisionUpper G q) x[i.val] - x[i.val]

def snap (G : Network n m) (q x : Vec (dim G)) := Newton.shift x (snapError G q x)

theorem snap_coord (G : Network n m) (q x : Vec (dim G)) (i : Fin (dim G)) :
    (snap G q x)[i.val] = roundDown (precisionUpper G q) x[i.val] := by
  simp [snap, snapError, Newton.shift]

/-- Compute the common precision once. For a coordinate in the barrier
box, a sequence of comparisons computes the dyadic floor. -/
def snapByBisection (G : Network n m) (q x : Vec (dim G)) : Vec (dim G) :=
  let k := precisionUpper G q
  Vector.ofFn fun i =>
    let v := x[i.val]
    if 0 ≤ v ∧ v < 8 then (BitRounding.Bisection.snap k v).value else roundDown k v

@[csimp] theorem snap_eq_snapByBisection : @snap = @snapByBisection := by
  funext n m G q x
  apply Vector.ext
  intro j hj
  let i : Fin (dim G) := ⟨j, hj⟩
  change (snap G q x)[i.val] = (snapByBisection G q x)[i.val]
  rw [snap_coord]
  simp only [snapByBisection, Vector.getElem_ofFn]
  split
  · rename_i box
    exact (BitRounding.Bisection.snap_eq_roundDown _ _ box.1 box.2).symm
  · rfl

theorem coordinate_box (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (i : Fin (dim G)) : 0 < x[i.val] ∧ x[i.val] < 8 := by
  have lo := inter (lower i) (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, List.mem_finRange _, by simp⟩))
  have hi := inter (upper i) (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, List.mem_finRange _, by simp⟩))
  rw [lower_slack] at lo
  rw [upper_slack] at hi
  exact ⟨lo, by linarith⟩

private theorem abs_le_num (a : ℚ) : |a| ≤ (a.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  conv_lhs => rw [← Rat.num_div_den a, abs_div, abs_of_nonneg (by positivity : (0:ℚ) ≤ a.den)]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.den)).2
  exact le_mul_of_one_le_right (by positivity) hd

private theorem start_difference (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) : pairing (start G) q - pairing x q ≤ 4 * numeratorMass q := by
  simp only [pairing, numeratorMass, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl, hu⟩ := coordinate_box G inter i
  have four : |(4:ℚ) - x[i.val]| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [start, Vector.getElem_replicate]
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul four (abs_le_num _) (abs_nonneg _) (by norm_num)

theorem reciprocal_slack (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (center : energy G x (direction G x q).value ≤ 1/64)
    (j : RowIndex G) : 1 ≤ (inverseSlackBudget G q : ℚ) * slack (row G j) x := by
  have cert := gap_certificate G inter q (δ := 1/8) (by norm_num) (by norm_num)
    (by norm_num at *; exact center)
  have mem (i : RowIndex G) : row G i ∈ rows G := List.getElem_mem _
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : RowIndex G => slack (row G i) (start G) * multiplier G x q i)
    (fun i _ => mul_nonneg (start_interior G _ (mem i)).le (cert.1 i)) (Finset.mem_univ j)
  rw [← gap_identity G inter q (start G)] at h
  have hmul : multiplier G x q j ≤ pairing (start G) q - dualValue G x q :=
    (le_mul_of_one_le_left (cert.1 j) (start_slack G _ (mem j))).trans h
  have hin : 0 < slack (row G j) x := inter _ (mem j)
  have hrel := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : RowIndex G => (relative G x (direction G x q).value i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hsq : (relative G x (direction G x q).value j)^2 ≤ 1/64 := hrel.trans center
  have half : 1/2 ≤ 1 - relative G x (direction G x q).value j := by
    nlinarith [sq_nonneg (relative G x (direction G x q).value j - 1/2)]
  unfold multiplier at hmul
  have hnum := (div_le_iff₀ hin).mp hmul
  have up : 2 * (pairing (start G) q - dualValue G x q) ≤ inverseSlackBudget G q := by
    have hdiff := start_difference G inter q
    have hgap := cert.2.2
    unfold inverseSlackBudget
    push_cast
    linarith [show (0:ℚ) ≤ (rows G).length by positivity]
  have main := mul_le_mul_of_nonneg_right up hin.le
  linarith only [half, hnum, main]

theorem snap_energy (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (center : energy G x (direction G x q).value ≤ 1/64) :
    energy G x (snapError G q x) ≤ 1/1024 := by
  let R : ℚ := (rows G).length
  let B : ℚ := inverseSlackBudget G q
  let S : ℚ := BitRounding.scale (precisionUpper G q)
  have r0 : 0 ≤ R := by dsimp [R]; positivity
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have s0 : 0 < S := by dsimp [S]; exact_mod_cast BitRounding.scale_pos (precisionUpper G q)
  have hs : 96 * (R+1) * B ≤ S := by
    dsimp [S, R, B, BitRounding.scale, precisionUpper]
    exact_mod_cast (Nat.lt_size_self (96 * ((rows G).length + 1) * inverseSlackBudget G q)).le
  have coords (i : Fin (dim G)) : |(snapError G q x)[i.val]| ≤ 1/S := by
    have err := BitRounding.roundDown_error (precisionUpper G q) x[i.val]
    simp only [snapError, Vector.getElem_ofFn]
    rw [abs_sub_comm, abs_of_nonneg err.1]
    exact err.2.le
  have h := rounding_energy_of_coordinates G inter _ (ε := 1/S) (B := B)
    (by positivity) coords (reciprocal_slack G inter q center)
  change energy G x (snapError G q x) ≤ R * (3 * (1/S) * B)^2 at h
  apply h.trans
  have small : 3 * (1/S) * B ≤ 1/(32*(R+1)) := by
    rw [show 3*(1/S)*B = 3*B/S by ring]
    apply (div_le_div_iff₀ s0 (show 0 < 32*(R+1) by positivity)).2
    nlinarith only [hs]
  have square := (sq_le_sq₀ (by positivity : 0 ≤ 3*(1/S)*B) (by positivity)).2 small
  refine (mul_le_mul_of_nonneg_left square r0).trans ?_
  have pos : 0 < (R+1)^2 := by positivity
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  nlinarith [sq_nonneg R]

theorem snap_bits (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (i : Fin (dim G)) :
    (snap G q x)[i.val].num.natAbs.size ≤ precisionUpper G q + 4 ∧
    (snap G q x)[i.val].den.size ≤ precisionUpper G q + 1 := by
  rw [snap_coord]
  have box := coordinate_box G inter i
  have h := BitRounding.roundDown_bits (precisionUpper G q) 3 x[i.val]
    (by rw [abs_of_nonneg box.1.le]; norm_num; exact box.2.le)
  omega

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier
