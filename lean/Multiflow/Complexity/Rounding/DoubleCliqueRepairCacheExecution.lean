import Multiflow.Complexity.Rounding.DoubleCliqueRepairLoopExecution
import Multiflow.Complexity.Rounding.DoubleCliqueRepairCacheInput

/-! Build the cached projector on the same suffixes as prepare. Each column
first reads the sparse unit column, then applies the old projector, computes
the squared residual norm once and writes every entry of the updated table.
Dot products of dense rows use the finite-index summation order of dotRow. -/
namespace Multiflow.DoubleClique.RepairCacheExecution

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Table)
open Multiflow.AlgorithmArithmeticCG
open CachedRepairProjectionBits RepairNewtonBits CompactTightSystem
open private CachedRepairProjection.build CachedRepairProjection.addColumn
  CachedRepairProjection.residual CachedRepairProjection.unitColumn CachedRepairProjection.readTable
  from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
open private CachedRepairProjectionBits.unitVec from Multiflow.Complexity.Rounding.DoubleCliqueCachedRepairProjectionBits
open private RepairExecutionWrites.dense RepairExecutionWrites.dotRow_length RepairExecutionWrites.dotRow_bounded
  from Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWrites
open private RepairCGExecution.scan_fits from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairCGExecution
open private CGWrites.dotWrites CGWrites.dot_length CGWrites.dot_read from Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
open private RecursiveInputRegisters.dot_fit from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {m r : ℕ}

private def each {m : ℕ} (f : Fin m → List ℚ) := (List.ofFn f).flatten

private theorem each_length {m : ℕ} (f : Fin m → List ℚ) (n : ℕ) (h : ∀ i,(f i).length=n) :
    (each f).length = m*n := by
  simp only [each,List.length_flatten,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,h,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

private theorem each_mem {m : ℕ} {f : Fin m → List ℚ} {z : ℚ} (hit : z∈each f) :
    ∃ i, z∈f i := by
  obtain ⟨xs,hx,hz⟩ := List.mem_flatten.mp hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨i,hz⟩

private def project (T : Table m) (c : Vec m) :=
  each fun i => (RepairExecutionWrites.dotRow T c i).2.map RepairExecutionWrites.Event.observed

private def corrections (T : Table m) (w scaled : Vec m) :=
  each fun i : Fin m => each fun j : Fin m =>
    let z := w[i]*scaled[j]
    [z,T[i][j]+z]

private def nextTable (A : SparseNewton.Entries m r) (j : Fin r) (T : Table m) : Table m × List ℚ :=
  let c := (CachedRepairProjection.unitColumn A j).value
  let w := CachedRepairProjection.residual T c
  let norm := (dot w w).value
  let scaled := Vector.ofFn fun j : Fin m => w[j]/norm
  let out := Vector.ofFn fun i : Fin m => Vector.ofFn fun j : Fin m => T[i][j]+w[i]*scaled[j]
  let writes := RepairCGExecution.scanWrites (CachedRepairProjectionBits.unitVec j) A ++ project T c ++
    (List.ofFn (coordinates w)) ++ CGWrites.dotWrites w w (List.finRange m) ++
    (List.ofFn (coordinates scaled)) ++ corrections T w scaled
  (out,writes)

private theorem nextTable_value (A : SparseNewton.Entries m r) (j : Fin r) (T : Table m) :
    (nextTable A j T).1 =
      (CachedRepairProjection.addColumn T (CachedRepairProjection.unitColumn A j).value).value := rfl

private theorem column_length (A : SparseNewton.Entries m r) (j : Fin r) (T : Table m) :
    (nextTable A j T).2.length = (CachedRepairProjection.unitColumn A j).ops +
      (CachedRepairProjection.addColumn T (CachedRepairProjection.unitColumn A j).value).ops := by
  have dense (c : Vec m) : (project T c).length=m*(2*m) := by
    apply each_length
    intro i
    simp only [List.length_map,RepairExecutionWrites.dotRow_length]
  have square (w t : Vec m) : (corrections T w t).length=m*(m*2) := by
    apply each_length
    intro i
    apply each_length
    intro j
    rfl
  simp only [nextTable,List.length_append, List.length_ofFn,RepairCGExecution.scan_length,
    CGWrites.dot_length,List.length_finRange,dense,square,CachedRepairProjection.addColumn,dot_ops,
    CachedRepairProjection.unitColumn,CachedRepairProjectionBits.unitVec,SparseNewton.multiply_ops] <;> ring

/-- The pair stores the returned matrix and the writes used to obtain it.
The list of columns is read from the tail, as in the cache constructor. -/
def replay (A : SparseNewton.Entries m r) : List (Fin r) → Table m × List ℚ
  | [] => (Vector.replicate m (Vector.replicate m 0),[])
  | j :: js =>
    let old := replay A js
    let step := nextTable A j old.1
    (step.1,old.2 ++ step.2)

theorem replay_spec (A : SparseNewton.Entries m r) (xs : List (Fin r)) :
    (replay A xs).1=(CachedRepairProjection.build A xs).value ∧
    (replay A xs).2.length=(CachedRepairProjection.build A xs).ops := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    constructor
    · simp only [replay,CachedRepairProjection.build,ih.1,nextTable_value]
    · simp only [replay,CachedRepairProjection.build,List.length_append,ih.1,ih.2,column_length] <;> omega

private theorem column_width {A : SparseNewton.Entries m r} {W : ℕ} (h : RepairCacheInput.Registers A W)
    (j : Fin r) (before tail : List (Fin r)) (eqn : List.finRange r=before++j::tail) :
    ∀ z ∈ (nextTable A j (CachedRepairProjection.build A tail).value).2, InputPolynomial.numdenWidth z≤W+1 := by
  obtain ⟨scan,step⟩ := h.step j before tail eqn
  have pay {u : ℚ} {k : ℕ} (fit : Fits k u) (mem : k∈RepairCacheInput.widths m r A.length) :
      InputPolynomial.numdenWidth u≤W+1 := (InputPolynomial.fits_length fit).trans ((h.sizes _ mem).trans (Nat.le_succ _))
  have dense := RepairExecutionWrites.dense (W:=W) step.projection
    (h.sizes _ (by simp [RepairCacheInput.widths])) (h.sizes _ (by simp [RepairCacheInput.widths]))
  intro z hit
  simp only [nextTable,List.mem_append] at hit
  rcases hit with (((((hs|hd)|hw)|hn)|ht)|hc)
  · exact pay (RepairCGExecution.scan_fits scan z hs) (by simp [RepairCacheInput.widths])
  · obtain ⟨i,hi⟩ := each_mem hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    have bound := RepairExecutionWrites.dotRow_bounded dense i e he
    cases e with
    | test t x => exact InputPolynomial.fits_length bound.2
    | write x => exact InputPolynomial.fits_length bound
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact pay (step.residuals i) (by simp [RepairCacheInput.widths])
  · exact pay (RecursiveInputRegisters.dot_fit step.squares
      (CGWrites.dot_read (by simp : (List.finRange m).length ≤ m) hn)) (by simp [RepairCacheInput.widths])
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    have entry := pay (step.scaled i) (by simp [RepairCacheInput.widths])
    simpa only [coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using entry
  · obtain ⟨i,hi⟩ := each_mem hc
    obtain ⟨j,hj⟩ := each_mem hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · have entry := pay (step.correction i j) (by simp [RepairCacheInput.widths])
      simpa only [coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using entry
    · have entry := pay (step.stored i j) (by simp [RepairCacheInput.widths])
      simpa only [CachedRepairProjection.readTable,CachedRepairProjection.addColumn,
        Fin.getElem_fin,Vector.getElem_ofFn] using entry

theorem replay_width {A : SparseNewton.Entries m r} {W : ℕ} (h : RepairCacheInput.Registers A W) :
    ∀ z ∈ (replay A (List.finRange r)).2, InputPolynomial.numdenWidth z≤W+1 := by
  have suffix (tail : List (Fin r)) (before : List (Fin r)) (eqn : List.finRange r=before++tail) :
      ∀ z ∈ (replay A tail).2, InputPolynomial.numdenWidth z≤W+1 := by
    induction tail generalizing before with
    | nil => simp [replay]
    | cons j js ih =>
      intro z hz
      rcases List.mem_append.mp hz with old | here
      · exact ih (before++[j]) (by simpa [List.append_assoc] using eqn) z old
      · rw [(replay_spec A js).1] at here
        exact column_width h j before js eqn z here
  exact suffix _ [] rfl

/-- Accumulate one cache construction for each query whose sign-repair
guard actually calls the Newton phase. The chosen label can come from
the original graph or its doubled capacity search. -/
def executed {n t : ℕ} {G : Network n t} (hn : 0<n) (ht : 0<t) (d : Fin G.nE → ℕ) :=
  let A := signCells (RepairLoopExecution.cells hn ht d)
  (RepairLoopExecution.calls hn ht d).flatMap fun _ => (replay A (List.finRange _)).2

theorem executed_charge {n t : ℕ} {G : Network n t} (hn : 0<n) (ht : 0<t) (d : Fin G.nE → ℕ) :
    let A := signCells (RepairLoopExecution.cells hn ht d)
    let R := replay A (List.finRange _)
    R.1=(CachedRepairProjection.prepare A).value ∧
    (executed hn ht d).length=(RepairLoopExecution.calls hn ht d).length*(CachedRepairProjection.prepare A).ops := by
  dsimp only
  obtain ⟨same,count⟩ := replay_spec (signCells (RepairLoopExecution.cells hn ht d)) (List.finRange _)
  refine ⟨same,?_⟩
  unfold executed CachedRepairProjection.prepare
  dsimp only
  induction RepairLoopExecution.calls hn ht d with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,count,ih]
    exact Nat.add_comm ..

theorem original :
    ∃ C k : ℕ, ∀ {n t : ℕ} {G : Network n t} (hn : 0<n) (ht : 0<t) (c d : Fin G.nE → ℕ),
      (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ z ∈ executed hn ht d, InputPolynomial.numdenWidth z ≤ C*(InputPolynomial.input G c)^k := by
  obtain ⟨A,k,budget⟩ := RepairCacheInput.physical
  refine ⟨A+1,k,?_⟩
  intro n t G hn ht c d _ z hit
  obtain ⟨q,entered,mem⟩ := List.mem_flatMap.mp hit
  have regs := budget hn G c (OptimizedPricing.RoundedGridReply.original hn ht d).1.val
  have bound := replay_width regs z mem
  have pos : 0<InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  have pow := pow_pos pos k
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Multiflow.DoubleClique.RepairCacheExecution
