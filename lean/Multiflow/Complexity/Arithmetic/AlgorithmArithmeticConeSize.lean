import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeBudget
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGInteger
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Zify

/-! A dimension-only soft bound for polynomial-height starting bases.
The inverse numerator and determinant bounds follow from the physical
input matrix; they need not be provided separately. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix
variable {p : Nat}

private theorem det_bits (M : Mat p) {a h : Nat} (shape : p≤2^h) (entries : Height M ((2:ℤ)^a)) :
    |M.det| ≤ (2:ℤ)^(p*(a+h)) := by
  have f : p.factorial≤(2^h)^p :=
    (Nat.factorial_le_pow p).trans (Nat.pow_le_pow_left shape _)
  calc
    _ ≤ (p.factorial:ℤ)*((2:ℤ)^a)^p := Multiflow.AlgorithmArithmeticCG.det_height M _ entries
    _ ≤ ((2:ℤ)^h)^p*((2:ℤ)^a)^p := mul_le_mul_of_nonneg_right (by exact_mod_cast f) (by positivity)
    _ = _ := by rw [←mul_pow,←pow_add,←pow_mul];congr 1;ring

theorem Frame.initial_height (f : Frame p) {a h : Nat} (shape : p≤2^h) (ha : Height f.A ((2:ℤ)^a)) :
    f.d≤2^(p*(a+h)) ∧ Height f.Z ((2:ℤ)^(p*(a+h))) := by
  have absdet : |f.A.det|=(f.d:ℤ) := by rw [←f.modulus_abs,Int.natCast_natAbs]
  have det := det_bits f.A shape ha
  rw [absdet] at det
  refine ⟨by exact_mod_cast det,?_⟩
  have eq := congrArg (fun m : Mat p=>m*f.A.adjugate) f.left
  dsimp only at eq
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at eq
  intro i j
  have cell := congrArg (fun m : Mat p=>|m i j|) eq
  change |f.A.det * f.Z i j|=|(f.d:ℤ)*f.A.adjugate i j| at cell
  rw [abs_mul,abs_mul,absdet,abs_of_nonneg (Int.natCast_nonneg _)] at cell
  rw [mul_left_cancel₀ (by exact_mod_cast f.positive.ne') cell,Matrix.adjugate_apply]
  apply det_bits _ shape
  intro r k
  by_cases cut : r=j
  · subst r
    simp only [Matrix.updateRow_self,Pi.single_apply]
    split <;> simp [one_le_pow₀ (by norm_num : (1:ℤ)≤2)]
  · simpa only [Matrix.updateRow_ne cut] using ha r k

set_option maxHeartbeats 2200000 in
private theorem budget_simplify (p a h : Nat) :
    let E := p*(a+h)
    let N := 4*p*E
    1+N*fullPivotBudget p (E+1) h (a+N*h) (E+N) ≤
      10^7*(p+1)^6*(1+a+h)^4 := by
  dsimp only
  unfold fullPivotBudget pivotBudget directionBudget rawBudget
  zify
  rw [←sub_nonneg]
  push_cast
  ring_nf
  positivity

/-- Scalar budget of the descent from the checked starting frame.
This includes both index scans, every numerical pivot kernel and all ray
and target coordinate changes. For polynomial-height initial entries,
a and ceil(log₂ p) are logarithmic in the dimension. -/
theorem Output.dimension_cost (f : Frame p) (x : Coords p) (out : Output f x)
    (a : Nat) (ha : Height f.A ((2:ℤ)^a)) :
    out.work≤10^7*(p+1)^6*(1+a+Nat.clog 2 p)^4 := by
  let h := Nat.clog 2 p
  let E := p*(a+h)
  let N := 4*p*E
  have hp : p≤2^h := Nat.le_pow_clog (by decide) _
  obtain ⟨det,hz⟩ := f.initial_height hp ha
  have dd : f.d < 2^(E+1) := det.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have cl : Nat.clog 2 f.d≤E := (Nat.le_pow_iff_clog_le (by decide)).1 det
  have rounds : out.pivots≤N := (out.rounds f x).trans (Nat.mul_le_mul_left _ cl)
  have cost := out.bills.total dd hp ha hz
    (Nat.add_le_add_left (Nat.mul_le_mul_right h rounds) a) (Nat.add_le_add_left rounds E)
  exact (cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rounds) 1)).trans (budget_simplify p a h)

end Multiflow.Algorithm.ArithmeticCone
