import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRepairPhase

/-! Cache the orthogonal projector for a rounded sign-repair phase. A new
column contributes one rank-one update to the stored matrix, and every
rounded Newton step subsequently uses that same matrix twice. -/
namespace Multiflow.DoubleClique.CachedRepairProjection

open Matrix Finset Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic Multiflow.AlgorithmArithmetic.InitialCentral
open InitialBox.Projection (Table Columns independent tableProduct coefficients foot normal_eq)
open private dyadic image from Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
open private advanceSparse from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private swapped from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)

variable {m r : ℕ}

private def readTable (T : Table m) : Matrix (Fin m) (Fin m) ℚ := fun i j => T[i][j]

private theorem apply_value (T : Table m) (v : Vec m) :
    coordinates (tableProduct T v).value = readTable T *ᵥ coordinates v := by
  funext i
  simp [coordinates,tableProduct,readTable,Matrix.mulVec,dotProduct]

private def residual (T : Table m) (c : Vec m) : Vec m :=
  let a := (tableProduct T c).value
  Vector.ofFn (fun i : Fin m => c[i] - a[i])

private theorem residual_value (T : Table m) (c : Vec m) :
    coordinates (residual T c) = coordinates c - readTable T *ᵥ coordinates c := by
  funext i
  have h := congrFun (apply_value T c) i
  simpa only [residual,coordinates,Fin.getElem_fin,Vector.getElem_ofFn,Pi.sub_apply] using
    congrArg (c[i]-·) h

/-- Store the residual and its normalized copy before writing the matrix.
Its squared norm is computed once for the entire new column. -/
private def addColumn (T : Table m) (c : Vec m) : Work (Table m) :=
  let w := residual T c
  let norm := dot w w
  let scaled := Vector.ofFn (fun j : Fin m => w[j]/norm.value)
  let out := Vector.ofFn fun i : Fin m => Vector.ofFn fun j : Fin m => T[i][j]+w[i]*scaled[j]
  ⟨out, 2*m*m+m+norm.ops+m+2*m*m⟩

private theorem add_action (T : Table m) (c : Vec m) (x : Space m) :
    let w := coordinates c-readTable T *ᵥ coordinates c
    readTable (addColumn T c).value *ᵥ x =
      readTable T *ᵥ x + (dotProduct w x / dotProduct w w) • w := by
  let w := coordinates (residual T c)
  have h : coordinates c - readTable T *ᵥ coordinates c = w := (residual_value T c).symm
  rw [show coordinates c - readTable T *ᵥ coordinates c = w from h]
  funext i
  change (∑ j, readTable (addColumn T c).value i j * x j) =
    (∑ j, readTable T i j*x j) + (dotProduct w x / dotProduct w w)*w i
  have entry (j : Fin m) : readTable (addColumn T c).value i j = readTable T i j+w i*(w j/dotProduct w w) := by
    simp only [readTable,addColumn,Fin.getElem_fin,Vector.getElem_ofFn,dot_value,w,coordinates]
  simp only [entry,add_mul,Finset.sum_add_distrib]
  congr 1
  simp only [dotProduct,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private def columnList (A : SparseNewton.Entries m r) (js : List (Fin r)) : List (Space m) :=
  js.map fun j i => SparseNewton.matrix A i j

private def unitColumn (A : SparseNewton.Entries m r) (j : Fin r) : Work (Vec m) :=
  SparseNewton.multiply A (Vector.ofFn fun k : Fin r => if k=j then 1 else 0)

private theorem column_value (A : SparseNewton.Entries m r) (j : Fin r) :
    coordinates (unitColumn A j).value = fun i => SparseNewton.matrix A i j := by
  rw [unitColumn,SparseNewton.multiply_value]
  funext i
  simp [coordinates,Matrix.mulVec,dotProduct,mul_ite]

private def build (A : SparseNewton.Entries m r) : List (Fin r) → Work (Table m)
  | [] => ⟨Vector.replicate m (Vector.replicate m 0),0⟩
  | j::js =>
    let old := build A js
    let c := unitColumn A j
    let next := addColumn old.value c.value
    ⟨next.value,old.ops+c.ops+next.ops⟩

private structure Projects (T : Table m) (cols : List (Space m)) : Prop where
  normal (x c : Space m) (inList : c ∈ cols) : dotProduct c (x-readTable T *ᵥ x)=0
  range (x y : Space m) (orth : ∀ c ∈ cols,dotProduct y c=0) :
    dotProduct y (readTable T *ᵥ x)=0

private theorem add_projects (T : Table m) (xs : List (Space m)) (old : Projects T xs) (c : Vec m) :
    Projects (addColumn T c).value (coordinates c :: xs) := by
  let P := readTable T
  let a := coordinates c
  let w := a-P *ᵥ a
  have wperp (d : Space m) (hd : d ∈ xs) : dotProduct d w=0 := old.normal a d hd
  have right (z : Space m) (hz : ∀ d∈xs, dotProduct d z=0) (v : Space m) :
      dotProduct z (P *ᵥ v)=0 := old.range _ _ (fun d hd => (dotProduct_comm z d).trans (hz d hd))
  have wP (v : Space m) : dotProduct w (P *ᵥ v)=0 := right _ wperp _
  have aw : dotProduct a w = dotProduct w w := by
    have h := (dotProduct_comm (P *ᵥ a) w).trans (wP a)
    change _ = dotProduct (a-P *ᵥ a) w
    rw [sub_dotProduct,h,sub_zero]
  have c_res (x : Space m) : dotProduct a (x-P *ᵥ x) = dotProduct w x := by
    have hit := right _ (old.normal x) a
    have hz := (dotProduct_comm (P *ᵥ a) (x-P *ᵥ x)).trans hit
    have h : dotProduct w (x-P *ᵥ x)=dotProduct a (x-P *ᵥ x) := by
      change dotProduct (a-P *ᵥ a) _ = _
      rw [sub_dotProduct,hz,sub_zero]
    rwa [dotProduct_sub,wP,sub_zero,eq_comm] at h
  constructor
  · intro x d hd
    rw [add_action]
    change dotProduct d (x-(P *ᵥ x+(dotProduct w x/dotProduct w w) • w))=0
    rw [←sub_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases List.mem_cons.mp hd with eq|inList
    · subst d
      change dotProduct a _ - _*dotProduct a w = 0
      rw [c_res,aw]
      by_cases h : dotProduct w w=0
      · have zero := (norm_zero w).mp h
        simp [zero]
      · rw [div_mul_cancel₀ _ h,sub_self]
    · rw [old.normal x d inList,wperp d inList,mul_zero,sub_zero]
  · intro x y hy
    rw [add_action]
    change dotProduct y (P *ᵥ x+(dotProduct w x/dotProduct w w) • w)=0
    have oldOrth : ∀ d∈xs,dotProduct y d=0 := fun d hd => hy _ (List.mem_cons_of_mem _ hd)
    have yw : dotProduct y w = 0 := by
      change dotProduct y (a-P *ᵥ a)=0
      rw [dotProduct_sub,old.range _ _ oldOrth,hy _ List.mem_cons_self,sub_self]
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,old.range _ _ oldOrth,yw,mul_zero,add_zero]

private theorem build_projects (A : SparseNewton.Entries m r) (js : List (Fin r)) :
    Projects (build A js).value (columnList A js) := by
  induction js with
  | nil =>
    constructor
    · simp [columnList]
    · intro x y _
      have zero : readTable (build A []).value = 0 := by
        funext i j; simp [readTable,build]
      simp [zero]
  | cons j js ih =>
    have next := add_projects (build A js).value (columnList A js) ih (unitColumn A j).value
    rw [column_value] at next
    exact next

/-- Set up the full cached orthogonal projector from sparse triples.
Repeated entries contribute to their column exactly as in the Newton solve. -/
def prepare (A : SparseNewton.Entries m r) := build A (List.finRange r)

theorem prepare_ops (A : SparseNewton.Entries m r) :
    (prepare A).ops = r*(2*A.length+4*m*m+4*m) := by
  have cost (js : List (Fin r)) : (build A js).ops = js.length*(2*A.length+4*m*m+4*m) := by
    induction js with
    | nil => simp [build]
    | cons j js ih =>
      simp only [build,List.length_cons,unitColumn,SparseNewton.multiply_ops,addColumn,dot_ops,ih]
      ring
  simpa [prepare] using cost (List.finRange r)

private theorem unique_projection (T : Table m) (C : Columns (Fin m) r) (full : independent C)
    (cols : List (Space m)) (h : Projects T cols)
    (members : ∀ a, a ∈ cols ↔ ∃ j : Fin r, a = fun i => C i j) (x : Space m) :
    readTable T *ᵥ x = image C x := by
  let P := readTable T
  have mem (j : Fin r) : (fun i => C i j) ∈ cols := (members _).mpr ⟨j,rfl⟩
  have auto := normal_eq C full x
  let d := P *ᵥ x - image C x
  have ker (j : Fin r) : dotProduct d (fun i => C i j)=0 := by
    rw [dotProduct_comm]
    change dotProduct _ (P *ᵥ x - image C x) = 0
    have old := h.normal x _ (mem j)
    have new : dotProduct (fun i => C i j) (x-image C x)=0 := congrFun auto j
    rw [dotProduct_sub] at old new ⊢
    linarith
  have w0 := h.range x d (by
    intro a ha
    obtain ⟨j,rfl⟩ := (members a).mp ha
    exact ker j)
  have orth : C.transpose *ᵥ d = 0 := by
    funext j
    exact (dotProduct_comm (fun i=>C i j) d).trans (ker j)
  have w1 : dotProduct d (image C x)=0 := by
    change dotProduct d (C *ᵥ _) = 0
    rw [dotProduct_mulVec,←mulVec_transpose,orth,zero_dotProduct]
  have z : dotProduct d d=0 := by
    change dotProduct d (P *ᵥ x - image C x)=0
    rw [dotProduct_sub,w1,w0,sub_zero]
  exact sub_eq_zero.mp ((norm_zero d).mp z)

/-- Each intermediate stored table is the orthogonal projector for exactly
the columns already processed. -/
theorem build_action (A : SparseNewton.Entries m r) (js : List (Fin r))
    (full : independent (fun i (k : Fin js.length) => SparseNewton.matrix A i (js.get k)))
    (x : Space m) : readTable (build A js).value *ᵥ x =
      image (fun i (k : Fin js.length) => SparseNewton.matrix A i (js.get k)) x := by
  apply unique_projection _ _ full _ (build_projects A js) _ x
  intro c
  constructor
  · intro hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    exact ⟨i,by rw [hi]⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨_,List.get_mem js i,rfl⟩

/-- The cached matrix acts as the same orthogonal projection used in the
exact affine reset. Its action is identified by the normal equations. -/
theorem prepare_action (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (x : Space m) : readTable (prepare A).value *ᵥ x = image (SparseNewton.matrix A) x := by
  apply unique_projection _ _ full _ (build_projects A _) _ x
  intro c
  constructor
  · intro hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩; exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

/-- The two rounded vectors are stored before either matrix-vector product.
The counters distinguish ordinary field operations from the two scalar floor
calls per coordinate in this version of the dyadic rounding primitive. -/
structure ResetWork (m : ℕ) where
  value : Point m
  arithmetic : ℕ
  floors : ℕ

private def roundScaled (scale : ℕ) (x : ℚ) : ℚ := (⌊x*(scale:ℚ)⌋:ℤ)/(scale:ℚ)

private theorem roundScaled_eq (k : ℕ) (x : ℚ) :
    roundScaled (BitRounding.scale k) x = BitRounding.roundDown k x := by
  rw [BitRounding.roundDown_eq_div]
  rfl

/-- Read the cached matrix twice. The complementary projection uses the
identity minus the same table. The scale is supplied once for the phase. -/
def resetWith (T : Table m) (base z : Point m) (scale : ℕ) : ResetWork m :=
  let dx := Vector.ofFn fun i : Fin m => roundScaled scale (z.x[i]-base.x[i])
  let ds := Vector.ofFn fun i : Fin m => roundScaled scale (z.s[i]-base.s[i])
  let px := tableProduct T dx
  let ps := tableProduct T ds
  let x := Vector.ofFn fun i : Fin m => base.x[i]+(dx[i]-px.value[i])
  let s := Vector.ofFn fun i : Fin m => base.s[i]+ps.value[i]
  ⟨⟨x,s,z.μ⟩,px.ops+ps.ops+9*m,2*m⟩

theorem reset_work (T : Table m) (base z : Point m) (scale : ℕ) :
    (resetWith T base z scale).arithmetic = 4*m*m+9*m ∧ (resetWith T base z scale).floors=2*m := by
  refine ⟨?_,rfl⟩
  change 2*m*m+2*m*m+9*m=_
  ring

theorem reset_eq (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base z : Point m) (k : ℕ) :
    (resetWith (prepare A).value base z (BitRounding.scale k)).value =
      RepairAffineRounding.reset (SparseNewton.matrix A) base z k := by
  let x := dyadic k (coordinates z.x-coordinates base.x)
  let s := dyadic k (coordinates z.s-coordinates base.s)
  let T := (prepare A).value
  have rounded (a b : Vec m) : coordinates (Vector.ofFn (fun i : Fin m =>
      roundScaled (BitRounding.scale k) (a[i]-b[i]))) = dyadic k (coordinates a-coordinates b) := by
    funext i
    simp only [dyadic,roundScaled_eq,coordinates,Fin.getElem_fin,Vector.getElem_ofFn,Pi.sub_apply]
  have projection (a b : Vec m) (i : Fin m) :
      (tableProduct T (Vector.ofFn (fun j : Fin m =>
        roundScaled (BitRounding.scale k) (a[j]-b[j])))).value[i] =
      image (SparseNewton.matrix A) (dyadic k (coordinates a-coordinates b)) i := by
    change coordinates (tableProduct _ _).value i = _
    rw [apply_value,rounded,prepare_action A full]
  unfold resetWith RepairAffineRounding.reset
  dsimp only
  congr 1 <;> apply Vector.ext <;> intro j hj
  · let i : Fin m := ⟨j,hj⟩
    change (Vector.ofFn _)[i.val] = (Vector.ofFn _)[i.val]
    simp only [Vector.getElem_ofFn,Fin.getElem_fin]
    change base.x[i]+(roundScaled (BitRounding.scale k) (z.x[i]-base.x[i])-_) =
      base.x[i]+(x i-image (SparseNewton.matrix A) x i)
    exact congrArg₂ (fun a b => base.x[i]+(a-b))
      (roundScaled_eq k (z.x[i]-base.x[i])) (projection z.x base.x i)
  · let i : Fin m := ⟨j,hj⟩
    change (Vector.ofFn _)[i.val] = (Vector.ofFn _)[i.val]
    simp only [Vector.getElem_ofFn,Fin.getElem_fin]
    exact congrArg (base.s[i]+·) (projection z.s base.s i)

/-- Carry both counters alongside the sparse Newton loop. The table and grid
scale are supplied to the loop once and shared by all recursive calls. -/
def runWith (A : SparseNewton.Entries m r) (T : Table m) (base : Point m) (scale : ℕ) :
    ℕ → ResetWork m
  | 0 => ⟨base,0,0⟩
  | j+1 =>
    let past := runWith A T base scale j
    let q := advanceSparse A (rate m) past.value
    let z := resetWith T base q.value scale
    ⟨z.value,past.arithmetic+q.ops+z.arithmetic,past.floors+z.floors⟩

theorem run_value (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base : Point m) (k j : ℕ) :
    (runWith A (prepare A).value base (BitRounding.scale k) j).value = RoundedRepairPhase.pointAt A base k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [runWith,RoundedRepairPhase.pointAt]
    rw [ih,reset_eq A full]

open private advance_cost from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne

theorem run_work (A : SparseNewton.Entries m r) (T : Table m) (base : Point m) (scale j : ℕ) :
    (runWith A T base scale j).arithmetic ≤ j*(36*(1+m+r+A.length)^2+4*m*m+9*m) ∧
      (runWith A T base scale j).floors = j*(2*m) := by
  induction j with
  | zero => simp [runWith]
  | succ j ih =>
    let prev := runWith A T base scale j
    let step := advanceSparse A (rate m) prev.value
    have cost := advance_cost A (rate m) prev.value
    obtain ⟨arith,floors⟩ := reset_work T base step.value scale
    change prev.arithmetic+step.ops+(resetWith T base step.value scale).arithmetic ≤ _ ∧
      prev.floors+(resetWith T base step.value scale).floors=_
    rw [arith,floors,ih.2]
    rw [Nat.succ_mul j (36*(1+m+r+A.length)^2+4*m*m+9*m),Nat.succ_mul j (2*m)]
    refine ⟨?_,rfl⟩
    have bound : prev.arithmetic≤_ := ih.1
    change step.ops≤_ at cost
    omega

/-- One preparation per phase, including its full sequence of calls to the
sparse Newton kernel. The counter shown covers projection setup, Newton, and
reset arithmetic; the grid scale and stopping parameters are setup inputs. -/
def phase (A : SparseNewton.Entries m r) (p : Fin m → ℚ) (K δ : ℚ) : ResetWork (symDim m) :=
  let cells := SparseNewton.extendEntries A
  let base := swapped p K
  let ratio := base.μ/PhaseOne.tolerance m K δ
  let k := RepairRounding.gridBits (symDim m) ratio
  let T := prepare cells
  let run := runWith cells T.value base (BitRounding.scale k) (steps (symDim m) ratio)
  ⟨run.value,T.ops+run.arithmetic,run.floors⟩

open private extended_independent from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

theorem phase_value (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) : (phase A p K δ).value = RoundedRepairPhase.phase A p K δ := by
  apply run_value
  rw [SparseNewton.extend_matrix]
  exact extended_independent _ full

end Multiflow.DoubleClique.CachedRepairProjection
