import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConeDirection

/-! Update all integer columns and the signed inverse when a cone ray
replaces one generator. The adjugate is used only to prove integrality of
the recorded rank-one updates. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
variable {p : Nat}

def replace (f : Frame p) (w : Direction f) (i : Fin p) := f.A.updateCol i (newRay f w)

theorem replace_det (f : Frame p) (w : Direction f) (i : Fin p) :
    f.s*(replace f w i).det=(w.W i:ℤ) := by
  have rel := pivot_determinant f.A w.W i f.d _ (newRay_eq f w)
  have h : (f.d:ℤ)*(f.s*(replace f w i).det)=(f.d:ℤ)*(w.W i:ℤ) := by
    calc
      _ = f.s*((f.d:ℤ)*(replace f w i).det) := by ring
      _ = f.s*((w.W i:ℤ)*f.A.det) := congrArg (f.s*·) rel
      _ = (f.s*f.A.det)*(w.W i:ℤ) := by ring
      _ = _ := by rw [f.determinant]
  exact mul_left_cancel₀ (by exact_mod_cast f.positive.ne') h

private theorem mul_ray (f : Frame p) (w : Direction f) :
    f.Z *ᵥ newRay f w = fun j=>(w.W j:ℤ) := by
  let W := fun j=>(w.W j:ℤ)
  have defn : (f.d:ℤ) • newRay f w = f.A *ᵥ W := funext (newRay_eq f w)
  have lhs := congrArg f.Z.mulVec defn
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,f.left,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at lhs
  funext j
  exact mul_left_cancel₀ (by exact_mod_cast f.positive.ne') (congrFun lhs j)

private theorem mul_replace (f : Frame p) (w : Direction f) (i : Fin p) :
    f.Z*(replace f w i)=((f.d:ℤ) • (1:Mat p)).updateCol i (fun r=>(w.W r:ℤ)) := by
  ext r k
  by_cases eq : k=i
  · subst k
    simpa [replace,Matrix.mul_apply,Matrix.mulVec,dotProduct] using congrFun (mul_ray f w) r
  · simpa only [replace,Matrix.mul_apply,Matrix.updateCol_ne eq] using congrFun (congrFun f.left r) k

private theorem special_row (D : ℤ) (W : Fin p → ℤ) (i r k : Fin p) (T : Mat p) :
    (((D • (1:Mat p)).updateCol i W)*T) r k =
        D*T r k + (W r-(if r=i then D else 0))*T i k := by
  have each (j : Fin p) :
      (((D • (1:Mat p)).updateCol i W) r j)*T j k=
        ((if j=r then D*T r k else 0) +
         if j=i then (W r-(if r=i then D else 0))*T i k else 0) := by
    by_cases hi : j=i
    · subst j
      by_cases hr : r=i
      · subst i;simp;ring
      · simp [hr,Ne.symm hr]
    · simp only [updateCol_ne hi,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_neg hi,add_zero]
      by_cases eq : j=r
      · subst j;simp
      · simp [eq,Ne.symm eq]
  simp only [Matrix.mul_apply,each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem inverse_rows (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i)
    (T : Mat p) (inverse : replace f w i*T=(w.W i:ℤ) • 1) :
    (∀ k,T i k=f.Z i k) ∧ ∀ r,r≠i → ∀ k,(w.W i:ℤ)*f.Z r k-(w.W r:ℤ)*f.Z i k=(f.d:ℤ)*T r k := by
  have mat := congrArg (f.Z*·) inverse
  dsimp only at mat
  rw [←Matrix.mul_assoc,mul_replace,Matrix.mul_smul,Matrix.mul_one] at mat
  have row (r k : Fin p) := congrFun (congrFun mat r) k
  simp only [special_row,Matrix.smul_apply,smul_eq_mul, Matrix.of_apply] at row
  have pivot (k) : T i k=f.Z i k := by
    have expr := row i k
    simp at expr
    exact mul_left_cancel₀ (by exact_mod_cast hi.ne') (by linear_combination expr : (w.W i:ℤ)*T i k=(w.W i:ℤ)*f.Z i k)
  refine ⟨pivot,?_⟩
  intro r hr k
  have expr := row r k
  rw [if_neg hr,sub_zero,pivot] at expr
  linarith

def nextNumerators (f : Frame p) (w : Direction f) (i : Fin p) : Mat p :=
  Matrix.of fun r k=>if r=i then f.Z i k else
    (signed ((w.W i:ℤ)*f.Z r k-(w.W r:ℤ)*f.Z i k) f.d).quot

def refine (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i) : Frame p := by
  let A := replace f w i
  let g := w.W i
  let Z := nextNumerators f w i
  let T : Mat p := f.s • A.adjugate
  have det := replace_det f w i
  have left : T*A=(g:ℤ) • 1 := by
    dsimp only [T];rw [Matrix.smul_mul,A.adjugate_mul,smul_smul,det]
  have right : A*T=(g:ℤ) • 1 := by
    dsimp only [T];rw [Matrix.mul_smul,A.mul_adjugate,smul_smul,det]
  have rows := inverse_rows f w i hi T right
  have numerator : Z=T := by
    ext r k
    by_cases hr : r=i
    · subst r; simp [Z,nextNumerators,rows.1]
    · simp only [Z,nextNumerators,Matrix.of_apply,if_neg hr,(signed_spec ..).1,rows.2 r hr k,
        Int.mul_ediv_cancel_left _ (show (f.d:ℤ)≠0 by exact_mod_cast f.positive.ne')]
  let R' := table i f.d g (f.Z i) (fun j=>(w.W j:ℤ)) f.R
  refine ⟨A,Z,Matrix.of (fun r k=>((R'.get k).rows.get r).value),g,hi,f.s,f.unit,det,
    numerator.symm ▸ left,numerator.symm ▸ right,?_⟩
  intro r k
  rw [numerator]
  exact table_exact i (by exact_mod_cast f.positive.ne') f.Z f.R T _ f.residue
    rows.1 rows.2 r k

end Multiflow.Algorithm.ArithmeticCone
