import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparseNewton
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

/-! Sparse realization of the symmetric phase-I short-step schedule. The
three-block extension, primal-dual starting point, rate and schedule are
prepared once. The counter includes rational comparisons to choose the number
of blocks. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Matrix Finset AlgorithmArithmeticCG
open AlgorithmArithmeticSparse.Newton.Schedule (rate steps block)
open private advanceAt from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRun
open private extended swapped blocks left mid right from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
variable {m r : ℕ}

private def leftEntries (A : Entries m r) : Entries (symDim m) (r+m) :=
  A.map fun z => (left z.1,z.2.1.castAdd m,z.2.2)
private def rightEntries (A : Entries m r) : Entries (symDim m) (r+m) :=
  A.map fun z => (right z.1,z.2.1.castAdd m,-z.2.2)
private def diagEntries (i : Fin m → Fin (symDim m)) (a : ℚ) : Entries (symDim m) (r+m) :=
  List.ofFn fun j => (i j,Fin.natAdd r j,a)

/-- Duplicate each original entry with the opposite sign in the last block
and add the three diagonal coefficients for each new coordinate. -/
def extendEntries (A : Entries m r) : Entries (symDim m) (r+m) :=
  leftEntries A ++ rightEntries A ++ diagEntries left 1 ++ diagEntries mid 1 ++ diagEntries right (-(1/2:ℚ))

theorem extend_length (A : Entries m r) : (extendEntries A).length = 2*A.length + 3*m := by
  simp [extendEntries,leftEntries,rightEntries,diagEntries]; omega

private theorem matrix_append (A B : Entries m r) (i : Fin m) (j : Fin r) :
    matrix (A++B) i j = matrix A i j + matrix B i j := by simp [matrix]

private theorem apart {a b : ℕ} (i : Fin a) (j : Fin b) : i.castAdd b ≠ Fin.natAdd a j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = a + j.val at h
  omega

private theorem apart_rev {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.natAdd a j ≠ i.castAdd b :=
  (apart i j).symm

private theorem zero_map {α : Type*} (xs : List α) : (xs.map fun _ => (0:ℚ)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa only [List.map_cons,List.sum_cons,zero_add] using ih

private theorem injectNat {a b : ℕ} (i j : Fin b) :
    Fin.natAdd a i = Fin.natAdd a j ↔ i = j := by simp [Fin.ext_iff]

private theorem diagTotal (i j : Fin m) (v : ℚ) :
    (∑ x, if x=i ∧ x=j then v else 0) = (if i=j then v else 0) := by
  by_cases eq : i=j
  · subst j; simp
  · have no (x : Fin m) : ¬ (x=i ∧ x=j) := fun h => eq (h.1.symm.trans h.2)
    simp only [no,if_false,Finset.sum_const_zero,eq]

private theorem signed (A : Entries m r) (f : Fin m × Fin r × ℚ → Prop) [DecidablePred f] :
    (A.map fun z => if f z then -z.2.2 else 0).sum =
      -(A.map fun z => if f z then z.2.2 else 0).sum := by
  induction A with
  | nil => simp
  | cons a as ih => by_cases h : f a <;> simp [h,ih,add_comm]

theorem extend_matrix (A : Entries m r) : matrix (extendEntries A) = extended (matrix A) := by
  funext i j
  refine Fin.addCases (motive := fun i => matrix (extendEntries A) i j = extended (matrix A) i j)
    (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) i
  all_goals
    refine Fin.addCases (motive := fun j => matrix (extendEntries A) _ j = extended (matrix A) _ j)
      (fun j => ?_) (fun j => ?_) j
  all_goals
    simp only [extendEntries,matrix_append]
    simp only [matrix,leftEntries,rightEntries,diagEntries,extended,blocks,left,mid,right,
      List.map_append,List.sum_append,List.map_map,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,
      Fin.addCases_left,Fin.addCases_right,Fin.castAdd_inj,injectNat,apart,apart_rev,
      false_and,and_false,if_false,diagTotal,signed,zero_map,Finset.sum_const_zero,zero_add,add_zero,neg_zero]


private def advanceSparse (A : Entries m r) (h : ℚ) (z : Point m) : Work (Point m) :=
  let move := step A (coordinates z.x) (coordinates z.s) z.μ h
  ⟨⟨Vector.ofFn (fun i : Fin m => z.x[i.val]+move.dx[i.val]),
    Vector.ofFn (fun i : Fin m => z.s[i.val]+move.ds[i.val]),(1-h)*z.μ⟩,move.ops+2*m+2⟩

private theorem advance_value (A : Entries m r) (h : ℚ) (z : Point m) :
    (advanceSparse A h z).value = (advanceAt h (matrix A) z).value := by
  obtain ⟨dx,ds⟩ := step_values A (coordinates z.x) (coordinates z.s) z.μ h
  simp only [advanceSparse,advanceAt,dx,ds]

private theorem advance_cost (A : Entries m r) (h : ℚ) (z : Point m) :
    (advanceSparse A h z).ops ≤ 36*(1+m+r+A.length)^2 := by
  have budget := step_ops A (coordinates z.x) (coordinates z.s) z.μ h
  change (step A _ _ _ _).ops+2*m+2 ≤ _
  nlinarith only [budget,Nat.zero_le m,Nat.zero_le r,Nat.zero_le A.length,
    Nat.zero_le (m*r),Nat.zero_le (m*A.length),Nat.zero_le (r*A.length),
    Nat.zero_le (m^2),Nat.zero_le (r^2),Nat.zero_le (A.length^2)]

private def runSparse (A : Entries m r) (h : ℚ) (z : Point m) (k : ℕ) : Work (Point m) :=
  Nat.repeat (fun (prev : Work (Point m)) =>
    let v := advanceSparse A h prev.value
    ⟨v.value,prev.ops+v.ops⟩) k ⟨z,0⟩

private theorem run_value (A : Entries m r) (z : Point m) (k : ℕ) :
    (runSparse A (rate m) z k).value = (run (matrix A) z k).value := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (advanceSparse A (rate m) (runSparse A (rate m) z k).value).value = _
    rw [ih,advance_value]; rfl

private theorem run_cost (A : Entries m r) (h : ℚ) (z : Point m) (k : ℕ) :
    (runSparse A h z k).ops ≤ k*(36*(1+m+r+A.length)^2) := by
  induction k with
  | zero => simp only [runSparse,Nat.repeat,Nat.zero_mul,le_refl]
  | succ k ih =>
    change (runSparse A h z k).ops+(advanceSparse A h (runSparse A h z k).value).ops ≤ _
    exact (Nat.add_le_add ih (advance_cost ..)).trans_eq (Nat.succ_mul ..).symm

/-- Startup charge for sparse negative copies, the cached initial point, the
threshold and rate, and the rational halving schedule. -/
def setup (A : Entries m r) (blocks : ℕ) := A.length+35*m+20+2*blocks+1

def iterate (A : Entries m r) (p : Fin m → ℚ) (K δ : ℚ) : Work (Point (symDim m)) :=
  let C := extendEntries A
  let z := swapped p K
  let η := PhaseOne.tolerance m K δ
  let count := countBlocks (z.μ/η)
  let h := rate (symDim m)
  let run := runSparse C h z (block (symDim m)*count.blocks)
  ⟨run.value,run.ops+A.length+35*m+20+count.ops⟩

theorem iterate_value (A : Entries m r) (p : Fin m → ℚ) (K δ : ℚ) :
    (iterate A p K δ).value = (PhaseOne.iterate (matrix A) p K δ).value := by
  simp only [iterate,PhaseOne.iterate,toTolerance,steps,BlockCount.correct,run_value,extend_matrix]

theorem iterate_ops (A : Entries m r) (p : Fin m → ℚ) (K δ : ℚ) :
    let q := (4/9) / PhaseOne.tolerance m K δ
    (iterate A p K δ).ops ≤ steps (symDim m) q * (1800*(1+m+r+A.length)^2) +
      setup A (Nat.clog 2 ⌈q⌉₊) := by
  dsimp only
  let C := extendEntries A
  let q := (4/9) / PhaseOne.tolerance m K δ
  let z := swapped p K
  let count := countBlocks q
  let k := block (symDim m)*count.blocks
  have count_eq : count.blocks = Nat.clog 2 ⌈q⌉₊ := count.correct
  have kk : k = steps (symDim m) q := by simp [k,count,steps,BlockCount.correct]
  have size : 1+symDim m+(r+m)+C.length ≤ 7*(1+m+r+A.length) := by
    simp only [C,extend_length,symDim]; omega
  have bound := run_cost C (rate (symDim m)) z k
  have sq := Nat.pow_le_pow_left size 2
  have stepBound : 36*(1+symDim m+(r+m)+C.length)^2 ≤ 1800*(1+m+r+A.length)^2 := by
    rw [Nat.mul_pow] at sq
    nlinarith only [sq,Nat.zero_le ((1+m+r+A.length)^2)]
  have total := bound.trans (Nat.mul_le_mul_left k stepBound)
  change (runSparse C _ z k).ops+A.length+35*m+20+count.ops ≤ _
  rw [count.ops_eq,count_eq]
  dsimp only [setup]
  change (runSparse C _ z k).ops + A.length + 35*m + 20 + (2*Nat.clog 2 ⌈q⌉₊+1) ≤
    steps (symDim m) q * _ + (A.length+35*m+20+2*Nat.clog 2 ⌈q⌉₊+1)
  rw [←kk]
  omega

end Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
