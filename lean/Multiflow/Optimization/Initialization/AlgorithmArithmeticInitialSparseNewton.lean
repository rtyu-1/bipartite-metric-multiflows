import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialNewton
import Batteries.Tactic.OpenPrivate

/-! Matrix-free primal-dual Newton for an affine system stored as rational
coordinate triples. Products by either orientation scan the input entries;
conjugate gradients sees the same normal operator as the dense solver. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Matrix Finset AlgorithmArithmeticCG
open InitialBox.Projection (Columns tableProduct)
open private ratio residual multiplier normalTable normal scaled_apply table_spec
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialNewton
variable {m r : ℕ}

abbrev Entries (m r : ℕ) := List (Fin m × Fin r × ℚ)

def matrix (A : Entries m r) : Matrix (Fin m) (Fin r) ℚ := fun i j =>
  (A.map (fun z => if z.1=i ∧ z.2.1=j then z.2.2 else 0)).sum

def flip (A : Entries m r) : Entries r m := A.map fun z => (z.2.1,z.1,z.2.2)

theorem matrix_flip (A : Entries m r) : matrix (flip A) = (matrix A).transpose := by
  ext i j
  simp [matrix,flip,Matrix.transpose_apply,Function.comp_def,and_comm,List.map_map]

/-- Accumulate one field product and one field addition per stored entry. -/
def multiply (A : Entries m r) (x : Vec r) : Work (Vec m) :=
  match A with
  | [] => ⟨Vector.replicate m 0,0⟩
  | z::zs =>
    let prev := multiply zs x
    let i := z.1
    ⟨prev.value.set i (prev.value[i]+z.2.2*x[z.2.1]),prev.ops+2⟩

theorem multiply_ops (A : Entries m r) (x : Vec r) :
    (multiply A x).ops = 2*A.length := by
  induction A with
  | nil => rfl
  | cons z zs ih =>
    change (multiply zs x).ops+2 = 2*(zs.length+1)
    omega

theorem multiply_value (A : Entries m r) (x : Vec r) :
    coordinates (multiply A x).value = matrix A *ᵥ coordinates x := by
  induction A with
  | nil => funext i; simp [multiply,matrix,coordinates,mulVec,dotProduct]
  | cons z zs ih =>
    funext i
    have prev := congrFun ih i
    change (multiply zs x).value[i] = _ at prev
    have row : (matrix (z::zs) *ᵥ coordinates x) i =
        (if z.1 = i then z.2.2*x[z.2.1] else 0) + (matrix zs *ᵥ coordinates x) i := by
      by_cases hit : z.1 = i <;>
        simp [matrix,Matrix.mulVec,dotProduct,hit,add_mul,Finset.sum_add_distrib,ite_mul,coordinates]
    rw [row]
    by_cases h : z.1 = i
    · subst i
      simp [coordinates,multiply,prev,add_comm]
    · have ne : z.1.val ≠ i.val := fun he => h (Fin.ext he)
      simpa [coordinates,multiply,h,ne] using prev

private theorem coords_ext {d : ℕ} {v w : Vec d} (h : coordinates v = coordinates w) : v = w := by
  apply Vector.ext
  intro i hi
  exact congrFun h ⟨i,hi⟩

private theorem array_eq {d} (v : Vec d) (f : Fin d → ℚ) (h : coordinates v = f) :
    v = Vector.ofFn f := by
  apply coords_ext
  funext i
  simpa [coordinates] using congrFun h i

/-- No normal matrix is built. Compute C p, multiply by t entrywise and
apply the stored transpose to that vector. -/
def product (A : Entries m r) (At : Entries r m) (t : Vec m) (v : Vec r) : Work (Vec r) :=
  let y := multiply A v
  let w := Vector.ofFn (fun i : Fin m => t[i]*y.value[i])
  let z := multiply At w
  ⟨z.value,y.ops+m+z.ops⟩

theorem product_value (A : Entries m r) (t : Vec m) :
    Realizes (product A (flip A) t) (normal (matrix A) (coordinates t)).mulVecLin := by
  intro v
  let y := multiply A v
  let w := Vector.ofFn (fun i : Fin m => t[i]*y.value[i])
  change coordinates (multiply (flip A) w).value = _
  rw [multiply_value,matrix_flip]
  change _ = normal (matrix A) (coordinates t) *ᵥ coordinates v
  rw [normal,←mulVec_mulVec,scaled_apply]
  have hw : coordinates w = fun i => coordinates t i * (matrix A *ᵥ coordinates v) i := by
    funext i
    have h := congrFun (multiply_value A v) i
    change (Vector.ofFn (fun j : Fin m => t[j]*y.value[j]))[i.val] = _
    rw [Vector.getElem_ofFn]
    exact congrArg (t[i]*·) h
  rw [hw]

private theorem cg_values {d} (p q : Product d) (same : ∀ v, (p v).value = (q v).value)
    (rhs : Vec d) : (AlgorithmArithmeticCG.solve p rhs).value = (AlgorithmArithmeticCG.solve q rhs).value := by
  have one (s : State d) : (AlgorithmArithmeticCG.step p s).value = (AlgorithmArithmeticCG.step q s).value := by
    simp only [AlgorithmArithmeticCG.step,same]
  have iter (k : ℕ) (s : State d) : (AlgorithmArithmeticCG.iterate p k s).value =
      (AlgorithmArithmeticCG.iterate q k s).value := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => by_cases h : s.rho = 0 <;> simp [AlgorithmArithmeticCG.iterate,h,one,ih]
  exact congrArg State.x (iter d (initial rhs).value)

def step (A : Entries m r) (x s : Fin m → ℚ) (μ h : ℚ) : NewtonStep m :=
  let t := ratio x s
  let b := residual x s ((1-h)*μ)
  let At := flip A
  let rhs := multiply At b
  let sol := AlgorithmArithmeticCG.solve (product A At t) rhs.value
  let ds := multiply A sol.value
  let dx := Vector.ofFn (fun i : Fin m => b[i]-t[i]*ds.value[i])
  ⟨dx,ds.value,2+6*m+rhs.ops+sol.ops+ds.ops⟩

theorem step_values (A : Entries m r) (x s : Fin m → ℚ) (μ h : ℚ) :
    (step A x s μ h).dx = (newton (matrix A) x s μ h).dx ∧
    (step A x s μ h).ds = (newton (matrix A) x s μ h).ds := by
  let t := ratio x s
  let b := residual x s ((1-h)*μ)
  let rhs := multiply (flip A) b
  have rh : rhs.value = Vector.ofFn ((matrix A).transpose *ᵥ coordinates b) :=
    array_eq _ _ ((multiply_value _ _).trans (by rw [matrix_flip]))
  let sol := AlgorithmArithmeticCG.solve (product A (flip A) t) rhs.value
  have eq : sol.value = (multiplier (matrix A) t b).value := by
    dsimp only [sol,multiplier]
    rw [rh]
    apply cg_values
    intro v
    apply coords_ext
    exact (product_value A t v).trans ((table_spec (matrix A) (coordinates t) v).symm)
  have ds : (multiply A sol.value).value =
      Vector.ofFn (matrix A *ᵥ coordinates (multiplier (matrix A) t b).value) :=
    array_eq _ _ ((multiply_value A sol.value).trans (by rw [eq]))
  constructor
  · change (Vector.ofFn fun i : Fin m => b[i]-t[i]*(multiply A sol.value).value[i]) = _
    rw [ds]; rfl
  · exact ds

theorem step_ops (A : Entries m r) (x s : Fin m → ℚ) (μ h : ℚ) :
    (step A x s μ h).ops ≤ 32*(1+m+r+A.length)^2 := by
  let t := ratio x s
  let b := residual x s ((1-h)*μ)
  let At := flip A
  let rhs := multiply At b
  let sol := AlgorithmArithmeticCG.solve (product A At t) rhs.value
  have len : At.length = A.length := by simp [At,flip]
  have each (v : Vec r) : (product A At t v).ops ≤ 4*A.length+m := by
    simp only [product,multiply_ops,len]
    omega
  have hsol := solve_within _ each rhs.value
  change sol.ops ≤ _ at hsol
  change 2+6*m+rhs.ops+sol.ops+(multiply A sol.value).ops ≤ _
  simp only [rhs,multiply_ops,len]
  nlinarith only [hsol,Nat.zero_le m,Nat.zero_le r,Nat.zero_le A.length,
    Nat.zero_le (m*r),Nat.zero_le (m*A.length),Nat.zero_le (r*A.length),
    Nat.zero_le (m^2),Nat.zero_le (r^2),Nat.zero_le (A.length^2)]

end Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
