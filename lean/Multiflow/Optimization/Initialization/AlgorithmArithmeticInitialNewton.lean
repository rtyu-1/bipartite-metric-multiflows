import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialCentral
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection

/-! Actual Newton directions for the initial LP's linearly constrained
primal and dual. Each call forms Cᵀdiag(x/s)C and uses exact CG; C holds
the columns spanning the dual row space. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral
open Matrix Finset AlgorithmArithmeticCG
open AlgorithmArithmetic.InitialBox.Projection (Columns independent Table tableProduct)
variable {m r : Nat}

private def scaled (C : Columns (Fin m) r) (t : Fin m→ℚ) : Columns (Fin m) r :=
  fun j k=>t j*C j k

private def normal (C : Columns (Fin m) r) (t : Fin m→ℚ) := C.transpose*scaled C t

private theorem scaled_apply (C : Columns (Fin m) r) (t : Fin m→ℚ) (v : Fin r→ℚ) :
    scaled C t *ᵥ v=fun j=>t j*(C *ᵥ v) j := by
  funext j
  simp [scaled,Matrix.mulVec,dotProduct,mul_sum,mul_assoc]

private theorem pair_eq (C : Columns (Fin m) r) (t : Fin m→ℚ) (u v : Fin r→ℚ) :
    dotProduct u (normal C t *ᵥ v)=∑ j,(C *ᵥ u) j*(t j*(C *ᵥ v) j) := by
  rw [normal,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,scaled_apply]
  rfl

private theorem normal_spd (C : Columns (Fin m) r) (full : independent C)
    (t : Fin m → ℚ) (pos : ∀ i,0<t i) : SPD (normal C t).mulVecLin := by
  constructor
  · intro u v
    change dotProduct (normal C t *ᵥ u) v = dotProduct u (normal C t *ᵥ v)
    rw [dotProduct_comm _ v,pair_eq,pair_eq]
    apply sum_congr rfl
    intro _ _
    ring
  · intro u nonzero
    change 0<dotProduct u (normal C t *ᵥ u)
    rw [pair_eq]
    apply sum_pos'
    · intro i _
      nlinarith only [mul_nonneg (pos i).le (sq_nonneg ((C *ᵥ u) i))]
    · have nz : ∃ i,(C *ᵥ u) i≠0 := by
        by_contra! all
        exact nonzero (full _ (funext all))
      obtain ⟨i,hi⟩:=nz
      exact ⟨i,mem_univ _,by nlinarith only [mul_pos (pos i) (sq_pos_of_ne_zero hi)]⟩

private def normalTable (C : Columns (Fin m) r) (t : Fin m → ℚ) : Table r :=
  let rows := Vector.ofFn (fun j : Fin m=>Vector.ofFn (fun k : Fin r=>t j*C j k))
  Vector.ofFn fun i : Fin r=>Vector.ofFn fun k : Fin r=> ∑ j : Fin m,C j i*rows[j.val][k.val]

private theorem table_spec (C : Columns (Fin m) r) (t : Fin m→ℚ) :
    Realizes (tableProduct (normalTable C t)) (normal C t).mulVecLin := by
  intro x
  funext i
  change (tableProduct (normalTable C t) x).value[i.val] =
    ((normal C t) *ᵥ coordinates x) i
  simp only [tableProduct,normalTable,Vector.getElem_ofFn,coordinates,Matrix.mulVec,dotProduct,
    normal,Matrix.mul_apply,scaled,Matrix.transpose_apply]
  rfl

private def ratio (x s : Fin m→ℚ) := Vector.ofFn (fun i=>x i/s i)
private def residual (x s : Fin m→ℚ) (target : ℚ) :=
  Vector.ofFn (fun i=>(target-x i*s i)/s i)

private def multiplier (C : Columns (Fin m) r) (t b : Vec m) : Work (Vec r) :=
  solve (tableProduct (normalTable C (coordinates t))) (Vector.ofFn (C.transpose *ᵥ coordinates b))

structure NewtonStep (m : Nat) where
  dx : Vec m
  ds : Vec m
  ops : Nat

def newton (C : Columns (Fin m) r) (x s : Fin m→ℚ) (μ h : ℚ) : NewtonStep m :=
  let target := (1-h)*μ
  let t := ratio x s
  let b := residual x s target
  let multipliers := multiplier C t b
  let v := Vector.ofFn (C *ᵥ coordinates multipliers.value)
  let u := Vector.ofFn (fun i : Fin m=>b[i.val]-t[i.val]*v[i.val])
  ⟨u,v,2+6*m+5*m*r+2*m*r*r+multipliers.ops⟩

theorem newton_ops (C : Columns (Fin m) r) (x s : Fin m→ℚ) (μ h : ℚ) :
    (newton C x s μ h).ops ≤ 2+6*m+5*m*r+2*m*r*r+2*r+r*(2*r*r+10*r+3) := by
  let t := ratio x s
  let b := residual x s ((1-h)*μ)
  have cost (v : Vec r) : (tableProduct (normalTable C (coordinates t)) v).ops≤2*r*r := le_rfl
  have bound := solve_within _ cost (Vector.ofFn (C.transpose *ᵥ coordinates b))
  change 2+6*m+5*m*r+2*m*r*r+(multiplier C t b).ops≤_
  exact Nat.add_le_add_left bound _ |>.trans_eq (by omega)

private theorem multiplier_eq (C : Columns (Fin m) r) (full : independent C) (t b : Vec m)
    (pos : ∀ i,0<coordinates t i) :
    normal C (coordinates t) *ᵥ coordinates (multiplier C t b).value=C.transpose *ᵥ coordinates b := by
  let u := Vector.ofFn (C.transpose *ᵥ coordinates b)
  calc
    _ = coordinates u := solve_exact _ _ (table_spec C _) (normal_spd C full _ pos) u
    _ = _ := by funext i;simp [u,coordinates]

theorem newton_equations (C : Columns (Fin m) r) (full : independent C) (x s : Fin m→ℚ)
    (μ h : ℚ) (xp : ∀ i,0<x i) (sp : ∀ i,0<s i) :
    let z := newton C x s μ h
    let dx := coordinates z.dx
    let ds := coordinates z.ds
    C.transpose *ᵥ dx=0 ∧ (∃ v,C *ᵥ v=ds) ∧
      (∀ i,s i*dx i+x i*ds i=(1-h)*μ-x i*s i) ∧ ∑ i,dx i*ds i=0 := by
  let t := ratio x s
  let b := residual x s ((1-h)*μ)
  let v := coordinates (multiplier C t b).value
  let ds := coordinates (newton C x s μ h).ds
  let dx := coordinates (newton C x s μ h).dx
  have dual : C *ᵥ v=ds := by funext i;simp [v,ds,newton,t,b,coordinates]
  have scaledDs : scaled C (coordinates t) *ᵥ v = fun i=>coordinates t i*ds i := by
    rw [scaled_apply,dual]
  have primal : dx = coordinates b-scaled C (coordinates t) *ᵥ v := by
    rw [scaledDs];funext i
    simp [dx,ds,newton,coordinates,t,b]
  have poss (i) : 0<coordinates t i := by simpa [coordinates,t,ratio] using div_pos (xp i) (sp i)
  have law := multiplier_eq C full t b poss
  change normal C (coordinates t) *ᵥ v = _ at law
  have zero : C.transpose *ᵥ dx=0 := by
    rw [primal,mulVec_sub,mulVec_mulVec,←normal,law,sub_self]
  refine ⟨zero,⟨v,dual⟩,fun i=>?_,?_⟩
  · change s i*dx i+x i*ds i=_
    rw [primal,scaledDs]
    simp only [Pi.sub_apply,b,t,coordinates,residual,ratio,Vector.getElem_ofFn]
    field_simp [(sp i).ne']
  · change dotProduct dx ds=0
    rw [←dual,dotProduct_mulVec,←mulVec_transpose,zero,zero_dotProduct]

/-- End-to-end, one computed product-Newton step preserves the affine
equations, strict positivity and the central neighbourhood. -/
theorem newton_centered (C : Columns (Fin m) r) (full : independent C) (x s : Fin m→ℚ)
    (μ h : ℚ) (mp : 0<μ) (short : h≤1/100) (size : (m:ℚ)*h^2≤1/10000)
    (xp : ∀ i,0<x i) (sp : ∀ i,0<s i) (center : ∑ i,((x i*s i-μ)/μ)^2≤1/64) :
    let z := newton C x s μ h
    let xx := fun i=>x i+coordinates z.dx i
    let ss := fun i=>s i+coordinates z.ds i
    (∀ i,0<xx i ∧ 0<ss i) ∧ (∑ i,|xx i*ss i-(1-h)*μ|)≤(1-h)*μ/64 := by
  obtain ⟨_,_,eq,orth⟩ := newton_equations C full x s μ h xp sp
  exact newton_step _ _ _ _ _ _ mp short size xp sp center eq orth

end Multiflow.AlgorithmArithmetic.InitialCentral
