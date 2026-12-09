import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pivot selection and containment for a simplicial cone. The only
operations involving the target coordinates are ordered field operations. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix
variable {p : Nat}

abbrev Mat (p : Nat) := Matrix (Fin p) (Fin p) ℤ
abbrev Coords (p : Nat) := Fin p → ℚ

def current (A : Mat p) (b : Coords p) (k : Fin p) : ℚ := ∑ j,(A k j:ℚ)*b j

def nextCoords (b : Coords p) (W : Fin p → Nat) (i : Fin p) (d : Nat) : Coords p :=
  let t := b i/(W i:ℚ)
  fun j=>if j=i then (d:ℚ)*t else b j-(W j:ℚ)*t

theorem next_nonneg (b : Coords p) (W : Fin p → Nat) (i : Fin p) (d : Nat)
    (nn : ∀ j,0≤b j) (hi : 0<W i) (best : ∀ j,0<W j → b i/(W i:ℚ)≤b j/(W j:ℚ)) :
    ∀ j,0 ≤ nextCoords b W i d j := by
  intro j
  unfold nextCoords
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (nn _) (by exact_mod_cast hi.le))
  · by_cases pos : 0<W j
    · have h := (le_div_iff₀ (show (0:ℚ)<W j by exact_mod_cast pos)).mp (best j pos)
      linarith
    · simp [Nat.eq_zero_of_not_pos pos,nn j]

theorem preserve (A : Mat p) (b : Coords p) (W : Fin p → Nat) (i : Fin p) (d : Nat)
    (ray : Fin p → ℤ) (hi : 0<W i)
    (definition : ∀ k,(d:ℤ)*ray k = ∑ j,A k j*(W j:ℤ)) :
    current (A.updateCol i ray) (nextCoords b W i d)=current A b := by
  funext k
  let t := b i/(W i:ℚ)
  have total : (d:ℚ)*(ray k:ℚ)=∑ j,(A k j:ℚ)*(W j:ℚ) := by exact_mod_cast definition k
  have pivot : (W i:ℚ)*t=b i := by
    dsimp [t];field_simp [show (W i:ℚ)≠0 by exact_mod_cast hi.ne']
  have each (j : Fin p) :
      ((A.updateCol i ray) k j:ℚ)*(nextCoords b W i d j) =
        ((A k j:ℚ)*b j - (A k j:ℚ)*(W j:ℚ)*t) +
        (if j=i then (ray k:ℚ)*(d:ℚ)*t else 0) := by
    by_cases e : j=i
    · subst j
      simp only [updateCol_self,nextCoords,if_pos rfl]
      change (ray k:ℚ)*((d:ℚ)*t)=_+_
      rw [mul_assoc, pivot];simp;ring
    · simp only [updateCol_ne e,nextCoords,if_neg e,add_zero]
      dsimp only [t];ring
  simp only [current,each,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,←total]
  ring

theorem pivot_determinant (A : Mat p) (W : Fin p → Nat) (i : Fin p) (d : Nat)
    (ray : Fin p → ℤ) (definition : ∀ k,(d:ℤ)*ray k = ∑ j,A k j*(W j:ℤ)) :
    (d:ℤ)*(A.updateCol i ray).det = (W i:ℤ)*A.det := by
  rw [←A.det_updateCol_smul]
  have eqn : (d:ℤ) • ray = fun k=>∑ j,(W j:ℤ) • A k j := by
    funext k
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (A k _)] using definition k
  rw [eqn,Matrix.det_updateCol_sum,smul_eq_mul]

end Multiflow.Algorithm.ArithmeticCone
