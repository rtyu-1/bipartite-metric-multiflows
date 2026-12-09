import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportDenominator
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis

/-! Exact correction of a small rational equation residual. All changed
coordinates belong to an independent family of original integer columns. -/
namespace Multiflow.DoubleClique.KernelSnap
open Matrix Finset
open Multiflow.AlgorithmArithmetic.InitialBox
open Multiflow.AlgorithmArithmeticCG
variable {E d r : ℕ}

abbrev ZMatrix (E d : ℕ) := Matrix (Fin E) (Fin d) ℤ
def rational (B : ZMatrix E d) := B.map (Int.castRingHom ℚ)

private def cofactorBound (E M : ℕ) := E.factorial * (E*M^2+1)^E

/-- Uniform bound on coefficient amplification by an independent submatrix. -/
def factor (E M : ℕ) := E * (cofactorBound E M * (E*M))

theorem factor_eq (E M : ℕ) :
    factor E M = E * (E.factorial * (E*M^2+1)^E * (E*M)) := rfl

private theorem gram_height (B : ZMatrix E r) (M : ℕ) (small : ∀ i j, |B i j| ≤ M) (i j) :
    |(B.transpose*B) i j| ≤ ((E*M^2+1:ℕ):ℤ) := by
  have per (e : Fin E) : |B e i * B e j| ≤ (M:ℤ)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (small e i) (small e j) (abs_nonneg _) (Nat.cast_nonneg _)
  have bound := Multiflow.AlgorithmArithmeticCG.boundSum _ _ per
  push_cast
  exact bound.trans (by omega)

private theorem adj_bound {r E M : ℕ} (H : ZMatrix r r) (dim : r ≤ E)
    (small : ∀ i j, |H i j| ≤ ((E*M^2+1:ℕ):ℤ)) (i j) :
    |H.adjugate i j| ≤ (cofactorBound E M : ℤ) := by
  cases r with
  | zero => exact i.elim0
  | succ k =>
    have det := Multiflow.AlgorithmArithmeticCG.det_height (H.submatrix j.succAbove i.succAbove)
      ((E*M^2+1:ℕ):ℤ) (fun a b => small _ _)
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
    simp only [abs_neg,abs_one,one_pow,one_mul]
    apply det.trans
    have kE : k ≤ E := by omega
    exact_mod_cast (Nat.mul_le_mul (Nat.factorial_le kE)
      (Nat.pow_le_pow_right (by omega : 0<E*M^2+1) kE))

private theorem row_abs {n : ℕ} (u v : Fin n → ℚ) (A B : ℚ)
    (hu : ∀ i, |u i| ≤ A) (hv : ∀ i, |v i| ≤ B) (pos : 0 ≤ A) :
    |dotProduct u v| ≤ n*(A*B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (A*B) := sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hu j) (hv j) (abs_nonneg _) pos)
    _ = _ := by simp

/-- Every exact least-squares coefficient has a uniform cofactor bound,
even when the right-hand side lies outside the column space. -/
theorem coefficient_bound_normal (B : ZMatrix E r) (M : ℕ) (small : ∀ i j, |B i j| ≤ M)
    (ind : LinearIndependent ℚ (rational B).col) (x : Fin r → ℚ) (y : Fin E → ℚ)
    (sol : ((rational B).transpose * (rational B)).mulVec x = (rational B).transpose.mulVec y) (δ : ℚ) (hδ : 0 ≤ δ) (hy : ∀ e, |y e| ≤ δ) :
    ∀ j, |x j| ≤ (factor E M : ℚ)*δ := by
  let A := rational B
  let H := B.transpose * B
  let f := Int.castRingHom ℚ
  let T := H.map f
  have gram : T = A.transpose * A := Matrix.ext (fun i j => f.map_matrix_mul B.transpose B i j)
  have dim : r ≤ E := by simpa using ind.fintype_card_le_finrank
  have hinj : Function.Injective T.mulVec := by
    change Function.Injective T.mulVecLin
    rw [← LinearMap.ker_eq_bot,gram, Matrix.ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr ind
  have nz : H.det ≠ 0 := by
    have u := T.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    intro z
    exact u.ne_zero ((Int.cast_det (R:=ℚ) H).symm.trans (by rw [z,Int.cast_zero]))
  have det1 : (1:ℚ) ≤ |f H.det| := by
    have v : (1:ℤ) ≤ |H.det| := by
      have p := abs_pos.mpr nz
      omega
    change (1:ℚ) ≤ |(H.det:ℚ)|
    exact_mod_cast v
  let rhs := A.transpose.mulVec y
  have rhsSmall (i : Fin r) : |rhs i| ≤ (E:ℚ)*(M*δ) := by
    apply row_abs _ _ _ _ _ hy (Nat.cast_nonneg _)
    intro e
    change |(B e i : ℚ)| ≤ (M:ℚ)
    exact_mod_cast small e i
  have coeff (i j : Fin r) : |(H.adjugate.map f) i j| ≤ (cofactorBound E M : ℚ) := by
    change |(H.adjugate i j : ℚ)| ≤ _
    exact_mod_cast adj_bound H dim (gram_height B M small) i j
  have sys : T.mulVec x = rhs := by rw [gram]; exact sol
  have applied := congrArg (H.adjugate.map f).mulVec sys
  have left : H.adjugate.map f * T = (H.adjugate*H).map f :=
    Matrix.ext (fun i j => (f.map_matrix_mul H.adjugate H i j).symm)
  rw [Matrix.mulVec_mulVec,left,Matrix.adjugate_mul] at applied
  have id : (H.det • (1 : ZMatrix r r)).map f = f H.det • (1 : Matrix (Fin r) (Fin r) ℚ) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases h : i=j <;> simp [h]
  rw [id,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at applied
  intro j
  have val := congrFun applied j
  change f H.det * x j = _ at val
  have hd := row_abs ((H.adjugate.map f) j) rhs _ _ (coeff j) rhsSmall (Nat.cast_nonneg _)
  rw [←show f H.det*x j = dotProduct ((H.adjugate.map f) j) rhs from val,abs_mul] at hd
  have smallx : |x j| ≤ (r:ℚ)*((cofactorBound E M:ℚ)*(E*(M*δ))) :=
    (le_mul_of_one_le_left (abs_nonneg _) det1).trans hd
  have pos := mul_nonneg (Nat.cast_nonneg (cofactorBound E M))
    (mul_nonneg (Nat.cast_nonneg E) (mul_nonneg (Nat.cast_nonneg M) hδ))
  apply smallx.trans
  calc
    _ ≤ (E:ℚ)*((cofactorBound E M:ℚ)*(E*(M*δ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast dim) pos
    _ = _ := by unfold factor; push_cast; ring

/-- Applying the bound to an exactly represented residual or original column. -/
theorem coefficient_bound (B : ZMatrix E r) (M : ℕ) (small : ∀ i j, |B i j| ≤ M)
    (ind : LinearIndependent ℚ (rational B).col) (x : Fin r → ℚ) (y : Fin E → ℚ)
    (sol : (rational B).mulVec x = y) (δ : ℚ) (hδ : 0 ≤ δ) (hy : ∀ e, |y e| ≤ δ) :
    ∀ j, |x j| ≤ (factor E M : ℚ)*δ :=
  coefficient_bound_normal B M small ind x y (by rw [←Matrix.mulVec_mulVec,sol]) δ hδ hy

open Physical.ProjectedBasis
open private expand expand_at expand_off expand_apply from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis

theorem exact_coordinates (B : Projection.Columns (Fin E) r) (full : Projection.independent B)
    (y : Fin E → ℚ) (spans : ∃ w, B.mulVec w = y) :
    B.mulVec (coordinates (Projection.coefficients B y).value) = y := by
  obtain ⟨w,hw⟩ := spans
  let x := coordinates (Projection.coefficients B y).value
  have dir : B.mulVec (w-x) = Projection.foot B y := by rw [Matrix.mulVec_sub,hw]; rfl
  have ortho := Projection.orthogonal B full y (w-x)
  rw [dir] at ortho
  have z := dotProduct_self_eq_zero.mp ortho
  exact (sub_eq_zero.mp z).symm

/-- The projection changes only selected original coordinates. It works
for rectangular, rank-deficient, empty, and zero systems. -/
structure Report (C : ZMatrix E d) (v : Fin d → ℚ) where
  rank : ℕ
  selected : Fin rank ↪ Fin d
  independent : LinearIndependent ℚ (fun j e => (C e (selected j):ℚ))
  point : Vector ℚ d
  kernel : (rational C).mulVec (coordinates point) = 0
  unchanged : ∀ j, (∀ i, selected i ≠ j) → point[j] = v j
  close : ∀ (M : ℕ), (∀ e j, |C e j| ≤ M) → ∀ (δ : ℚ), 0 ≤ δ →
    (∀ e, |(rational C).mulVec v e| ≤ δ) → ∀ j, |point[j] - v j| ≤ (factor E M : ℚ)*δ
  ops : ℕ

/-- One exact rank reduction chooses independent original columns spanning
the image. Exact CG on their stored Gram matrix solves for the correction
coefficients. The input residual is tabulated before the normal-equation solve. -/
def solve (C : ZMatrix E d) (v : Fin d → ℚ) : Report C v := by
  let A := rational C
  let keep := Function.Embedding.refl (Fin E)
  let choice := selectWork A keep
  let data := choice.value
  let B := data.directions
  let trial := Vector.ofFn v
  have read_trial : coordinates trial = v := funext fun j => Vector.getElem_ofFn j.isLt
  let z := Vector.ofFn (A.mulVec (coordinates trial))
  let y := coordinates z
  have hy : y = A.mulVec v := by
    rw [←read_trial]
    exact funext fun i => Vector.getElem_ofFn i.isLt
  let correction := Projection.coefficients B y
  let x := coordinates correction.value
  let change := expand data.selected x
  let point := Vector.ofFn (fun j : Fin d => trial[j] - change j)
  have same (i j) : B i j = A i (data.selected j) := data.entry i j
  let Z : ZMatrix E data.rank := fun e j => C e (data.selected j)
  have integral : rational Z = B := Matrix.ext (fun i j => (same i j).symm)
  have lin : LinearIndependent ℚ B.col := Matrix.mulVec_injective_iff.mp
    (show Function.Injective B.mulVecLin from LinearMap.ker_eq_bot.mp
      (Matrix.ker_mulVecLin_eq_bot_iff.mpr data.independent))
  have spans : ∃ w, B.mulVec w = y := (data.spans y).mp ⟨v,hy.symm⟩
  have solved : B.mulVec x = y := exact_coordinates B data.independent y spans
  have applied : A.mulVec change = y := by
    rw [show A.mulVec change = Matrix.mulVec (fun i j => A i (data.selected j)) x
      from expand_apply A data.selected x,←show B = _ from Matrix.ext same,solved]
  have point_at (j : Fin d) : point[j] = v j - change j := by
    simp [point,trial,Fin.getElem_fin,Vector.getElem_ofFn]
  have ker : A.mulVec (coordinates point) = 0 := by
    rw [show coordinates point = v-change from funext point_at,Matrix.mulVec_sub,applied,hy,sub_self]
  refine ⟨data.rank,data.selected,?_,point,ker,?_,?_,
    choice.ops + 2*E*d + correction.ops + d*(2*data.rank+1)⟩
  · exact (show (fun j e => (C e (data.selected j):ℚ)) = B.col from
      funext fun j => funext fun e => (same e j).symm) ▸ lin
  · intro j off
    rw [point_at,show change j = 0 from expand_off _ _ _ off,sub_zero]
  · intro M small δ hδ hr j
    have bnd := coefficient_bound Z M (fun e j => small e (data.selected j))
      (integral.symm ▸ lin) x y (integral.symm ▸ solved) δ hδ (hy.symm ▸ hr)
    rw [point_at,sub_sub_cancel_left,abs_neg]
    by_cases live : ∃ i, data.selected i = j
    · obtain ⟨i,rfl⟩ := live
      exact (show change (data.selected i) = x i from expand_at _ _ i) ▸ bnd i
    · have off : ∀ i, data.selected i ≠ j := fun i eq => live ⟨i,eq⟩
      rw [show change j = 0 from expand_off _ _ _ off,abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hδ

/-- A normalized approximate sign inequality with allowance δ loses at most
one further cofactor multiple of δ under exact restoration of the equations. -/
theorem Report.lower {C : ZMatrix E d} {v : Fin d → ℚ} (out : Report C v)
    (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (δ : ℚ) (hδ : 0 ≤ δ)
    (hr : ∀ e, |(rational C).mulVec v e| ≤ δ) (j : Fin d) (bound : ℚ)
    (trial : bound - δ ≤ v j) : bound - ((factor E M : ℚ)+1)*δ ≤ out.point[j] := by
  have lo := (abs_le.mp (out.close M small δ hδ hr j)).1
  linarith

/-- Work depends on dimensions alone, even if the trial coordinates and
the input integer entries have large magnitudes. -/
theorem solve_work (C : ZMatrix E d) (v : Fin d → ℚ) :
    (solve C v).ops ≤ 40*(1+E+d)^3 := by
  let A := rational C
  let keep := Function.Embedding.refl (Fin E)
  let data := (selectWork A keep).value
  let B := data.directions
  let y := coordinates (Vector.ofFn (A.mulVec (coordinates (Vector.ofFn v))))
  have rk : data.rank ≤ d := (data.rank_le A keep).trans (min_le_right ..)
  have first := selectWork_le A keep
  have coeff := Projection.coefficients_ops B y
  simp only [Fintype.card_fin] at coeff
  change (selectWork A keep).ops + 2*E*d + (Projection.coefficients B y).ops + d*(2*data.rank+1) ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right first (2*E*d)) coeff) _).trans
  calc
    _ ≤ E*(4*d^2+2*d+1)+d^2+2*E*d+(2*E*d*(d+1)+2*d+d*(2*d*d+10*d+3))+d*(2*d+1) := by
      gcongr
    _ ≤ _ := by
      nlinarith only [Nat.zero_le E,Nat.zero_le d,Nat.zero_le (E*d),Nat.zero_le (E^2),
        Nat.zero_le (d^2),Nat.zero_le (E^3),Nat.zero_le (d^3),Nat.zero_le (E*d^2),Nat.zero_le (E^2*d)]

end Multiflow.DoubleClique.KernelSnap
