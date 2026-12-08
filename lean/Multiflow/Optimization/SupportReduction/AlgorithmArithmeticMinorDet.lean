import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Rational elimination for the determinants of physical basis minors. The
trailing matrix is stored at each step so that looking up an entry at a later
pivot does not repeat earlier elimination. -/
namespace Multiflow.AlgorithmArithmetic.MinorDet
open Matrix
open AlgorithmArithmeticCG (Work)

abbrev Square (n : Nat) := Matrix (Fin n) (Fin n) ℚ

private def firstPivot {n : Nat} (A : Square (n+1)) :=
  (List.finRange (n+1)).find? fun i => decide (A i 0 ≠ 0)

private abbrev Rows (n : Nat) := Vector (Vector ℚ n) n

private def entries {n : Nat} (t : Rows n) : Square n := fun i j => t[i][j]

private def trailing {n : Nat} (A : Square (n+1)) (p : Fin (n+1)) : Rows n :=
  Vector.ofFn fun i : Fin n =>
    let u := p.succAbove i
    let ratio := A u 0 / A p 0
    Vector.ofFn fun j : Fin n => A u j.succ - ratio * A p j.succ

private theorem expand {n : Nat} (A : Square (n+1)) (p : Fin (n+1)) (hp : A p 0 ≠ 0) :
    A.det = (-1 : ℚ)^p.val * A p 0 * (entries (trailing A p)).det := by
  let c (i : Fin (n+1)) : ℚ := if i=p then 0 else -(A i 0 / A p 0)
  let B : Square (n+1) := fun i j => A i j + c i * A p j
  have same : B.det = A.det := det_eq_of_forall_row_eq_smul_add_const c p
    (by simp [c]) (fun _ _ => rfl)
  have diagonal : B p 0 = A p 0 := by simp [B,c]
  have off (i : Fin (n+1)) (h : i ≠ p) : B i 0 = 0 := by
    dsimp [B,c]
    rw [if_neg h]
    rw [neg_mul, div_mul_cancel₀ _ hp, add_neg_cancel]
  have lower : B.submatrix p.succAbove Fin.succ = entries (trailing A p) := by
    ext i j
    simp [B,c,entries,trailing,Fin.succAbove_ne,sub_eq_add_neg]
  rw [←same,det_succ_column_zero,Finset.sum_eq_single p]
  · rw [diagonal, lower]
  · intro i _ h
    rw [off i h]
    ring
  · simp

/-- The bill reserves at most one pivot comparison per row, one division
per remaining row, and one multiply/subtract per trailing entry. -/
private def eliminateRows : (n : Nat) → Rows n → Work ℚ
  | 0, _ => ⟨1, 0⟩
  | n+1, t =>
    let A := entries t
    match firstPivot A with
    | none => ⟨0, n+1⟩
    | some p =>
      let next := eliminateRows n (trailing A p)
      let product := A p 0 * next.value
      ⟨if Even p.val then product else -product, next.ops + 2*n*n + 2*n + 3⟩

private theorem eliminateRows_value (n : Nat) (t : Rows n) :
    (eliminateRows n t).value = (entries t).det := by
  induction n with
  | zero => simp [eliminateRows]
  | succ n ih =>
    simp only [eliminateRows]
    split
    · rename_i h
      have zero (i : Fin (n+1)) : entries t i 0 = 0 := by
        simpa using (List.find?_eq_none.mp h i (List.mem_finRange i))
      exact (det_eq_zero_of_column_eq_zero 0 zero).symm
    · rename_i p h
      have hp : entries t p 0 ≠ 0 := of_decide_eq_true
        (List.find?_some (p := fun i => decide (entries t i 0 ≠ 0)) h)
      rw [ih,expand (entries t) p hp,neg_one_pow_eq_ite]
      split <;> ring

private theorem eliminateRows_ops (n : Nat) (t : Rows n) : (eliminateRows n t).ops ≤ 3*n^3 := by
  induction n with
  | zero => simp [eliminateRows]
  | succ n ih =>
    simp only [eliminateRows]
    split
    · nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]
    · rename_i p _
      have h := ih (trailing (entries t) p)
      nlinarith [Nat.zero_le (n^2)]

/-- In every recursive call the trailing entries are already stored in
a vector of vectors. A pivot lookup reads one entry of that table. -/
def eliminate (n : Nat) (A : Square n) : Work ℚ :=
  eliminateRows n (Vector.ofFn fun i => Vector.ofFn (A i))

theorem eliminate_value (n : Nat) (A : Square n) : (eliminate n A).value = A.det := by
  rw [eliminate, eliminateRows_value]
  congr 1
  ext i j
  simp [entries]

theorem eliminate_ops (n : Nat) (A : Square n) : (eliminate n A).ops ≤ 3*n^3 :=
  eliminateRows_ops _ _

/-- An integer matrix has integral determinant. The normalized rational at
the end of elimination therefore stores the integer result as its numerator. -/
def integer {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) : Work ℤ :=
  let result := eliminate n (A.map (Int.castRingHom ℚ))
  ⟨result.value.num, result.ops⟩

theorem integer_ops {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    (integer A).ops ≤ 3*n^3 := eliminate_ops n _

@[simp] theorem integer_value {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    (integer A).value = A.det := by
  change (eliminate n _).value.num = _
  rw [eliminate_value]
  exact (congrArg Rat.num ((Int.castRingHom ℚ).map_det A).symm).trans (Rat.num_intCast _)

end Multiflow.AlgorithmArithmetic.MinorDet
