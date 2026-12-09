import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Mathlib.Algebra.BigOperators.Fin

/-! A physical arc is converted to an integer numerator by testing its sign,
scaling its magnitude, and descending through the shared dyadic thresholds.
A rejected threshold performs a comparison; an accepted threshold also changes
the rational residual and adds the threshold to the integer answer. -/
namespace Multiflow.DoubleClique.GridQuantizationExecution

open OptimizedPricing SparseNewton RowDual
open Multiflow.AlgorithmArithmeticCG (Fits)
open private RawStepWork.powers RawStepWork.powers_val RawStepWork.descend
  from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private GridQuantWork.cell GridQuantWork.cell_spec GridQuantWork.width_spec GridQuantWork.tab_get
  from Multiflow.Optimization.Rounding.DoubleCliqueGridQuantWork
open private logCost from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private RoundedGridReply.nat_fits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedGridReply
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

/-- Each instruction has its actual operands. Its rational result, when
there is one, is also included in the register list. -/
inductive Instruction where
  | negative (x : ℚ)
  | le (threshold residual : ℚ)
  | negate (x : ℚ)
  | multiply (scale magnitude : ℚ)
  | subtract (residual threshold : ℚ)

def Instruction.registers : Instruction → List ℚ
  | .negative x => [x, 0]
  | .le t x => [t, x]
  | .negate x => [x, -x]
  | .multiply t x => [t, x, t*x]
  | .subtract x t => [x, t, x-t]

/-- One entry per charged rational operation. For a comparison this is the
tested input. The full list of operands is available in `registers`. -/
def Instruction.observed : Instruction → ℚ
  | .negative x | .le _ x => x
  | .negate x => -x
  | .multiply t x => t*x
  | .subtract x t => x-t

private theorem Instruction.observed_mem (i : Instruction) : i.observed ∈ i.registers := by
  cases i <;> simp [Instruction.observed,Instruction.registers]

def Instruction.isComparison : Instruction → Bool
  | .negative _ | .le _ _ => true
  | _ => false

structure Run (α : Type) where
  value : α
  code : List Instruction
  integerOps : ℕ

def descend : List ℕ → ℚ → Run ℕ
  | [], _ => ⟨0, [], 0⟩
  | t :: ts, x =>
    if (t : ℚ) ≤ x then
      let rest := descend ts (x-t)
      ⟨t + rest.value, .le t x :: .subtract x t :: rest.code, rest.integerOps+1⟩
    else
      let rest := descend ts x
      ⟨rest.value, .le t x :: rest.code, rest.integerOps⟩

private theorem descent_spec (ts : List ℕ) (x : ℚ) :
    (descend ts x).value = (RawStepWork.descend ts x).1 ∧
    (descend ts x).code.length + (descend ts x).integerOps = (RawStepWork.descend ts x).2 := by
  induction ts generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    by_cases h : (t:ℚ) ≤ x
    · obtain ⟨val,count⟩ := ih (x-t)
      constructor
      · simpa only [descend, RawStepWork.descend, if_pos h] using congrArg (fun a => t+a) val
      · simp only [descend, RawStepWork.descend, if_pos h, List.length_cons]
        omega
    · obtain ⟨val,count⟩ := ih x
      constructor
      · simpa only [descend, RawStepWork.descend, if_neg h] using val
      · simp only [descend, RawStepWork.descend, if_neg h, List.length_cons]
        omega

private theorem descent_comparisons (ts : List ℕ) (x : ℚ) :
    ((descend ts x).code.filter Instruction.isComparison).length = ts.length := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : (t:ℚ) ≤ x <;> simp [descend,h,Instruction.isComparison,ih]

def cell (K w : ℕ) (ts : List ℕ) (x : ℚ) : Run (ℤ × ℕ) :=
  if x < 0 then
    let r := descend ts ((K:ℚ)*(-x))
    ⟨(-(r.value : ℤ),w+1), .negative x :: .negate x :: .multiply K (-x) :: r.code, r.integerOps+1⟩
  else
    let r := descend ts ((K:ℚ)*x)
    ⟨((r.value : ℤ),w+1), .negative x :: .multiply K x :: r.code, r.integerOps⟩

theorem cell_spec (K w : ℕ) (ts : List ℕ) (x : ℚ) :
    (cell K w ts x).value = (GridQuantWork.cell K w ts x).1 ∧
      (cell K w ts x).code.length + (cell K w ts x).integerOps = (GridQuantWork.cell K w ts x).2 := by
  by_cases h : x<0
  · obtain ⟨val,count⟩ := descent_spec ts ((K:ℚ)*(-x))
    constructor
    · simp only [cell, GridQuantWork.cell, if_pos h, val]
    · simp only [cell, GridQuantWork.cell, if_pos h, List.length_cons]
      omega
  · obtain ⟨val,count⟩ := descent_spec ts ((K:ℚ)*x)
    constructor
    · simp only [cell, GridQuantWork.cell, if_neg h, val]
    · simp only [cell, GridQuantWork.cell, if_neg h, List.length_cons]
      omega

private def depth (K U : ℕ) := (K*(U+1)).log2+1

def quantize (K U : ℕ) (x : ℚ) : Run (ℤ × ℕ) :=
  cell K (depth K U) (RawStepWork.powers (depth K U)).2 x

theorem value (K U : ℕ) (x : ℚ) : (quantize K U x).value = GridArcs.quantize K U x :=
  (cell_spec ..).1.trans (GridQuantWork.cell_spec K U x).1

/-- The saved comparison count is exactly the number of recorded tests.
A failed threshold is still present in this count. -/
theorem comparison_count (K U : ℕ) (x : ℚ) :
    ((quantize K U x).code.filter Instruction.isComparison).length = (quantize K U x).value.2 := by
  have len (k : ℕ) : (RawStepWork.powers k).2.length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [RawStepWork.powers,ih]
  by_cases h : x<0 <;> simp [quantize,cell,h,Instruction.isComparison,descent_comparisons,len]

/-- The shared table's complete charge splits into integer setup and the
exact costs of the traced cell executions, for arbitrary arc values. -/
theorem table_charge (G : Network n m) (K U : ℕ) (arc : GridArcs.Flow G) :
    (GridQuantWork.build G K U arc).ops =
      20+n+m+G.nE+(logCost (K*(U+1)+1)).ops+depth K U +
        ∑ i : Fin (k n m), ∑ e : Fin G.nE,
          let r := quantize K U (arc (number.symm i) e)
          r.code.length + r.integerOps := by
  simp only [GridQuantWork.build, GridQuantWork.tab_get, GridQuantWork.width_spec, depth, quantize]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  exact (cell_spec ..).2.symm

private def Checked (W : ℕ) (op : Instruction) := ∀ z ∈ op.registers, Fits W z

private theorem current {W : ℕ} (k : ℕ) {x : ℚ}
    (trace : RoundedGridReply.FloorTrace W k x) : Fits W x := by
  cases k <;> exact trace.1

private theorem descent_checked {w B : ℕ} (le : w ≤ B) (k : ℕ) (x : ℚ)
    (trace : RoundedGridReply.FloorTrace w k x) :
    ∀ op ∈ (descend (RawStepWork.powers k).2 x).code, Checked B op := by
  induction k generalizing x with
  | zero => simp [RawStepWork.powers,descend]
  | succ k ih =>
    intro op hit
    let mid : ℕ := 2^k
    obtain ⟨cur,bound,tail⟩ := trace
    have hx : Fits B x := cur.widen le
    have ht : Fits B (mid : ℚ) := bound.widen le
    by_cases take : ((2^k : ℕ) : ℚ) ≤ x
    · simp only [RawStepWork.powers, RawStepWork.powers_val, descend, if_pos take, List.mem_cons] at hit
      simp only [if_pos take] at tail
      have diff := (current k tail.2).widen le
      rcases hit with rfl | rfl | next
      · simpa [Checked,Instruction.registers,mid] using And.intro ht hx
      · simpa [Checked,Instruction.registers,mid] using And.intro hx (And.intro ht diff)
      · exact ih (x-mid) tail.2 op next
    · simp only [RawStepWork.powers, RawStepWork.powers_val, descend, if_neg take, List.mem_cons] at hit
      simp only [if_neg take] at tail
      rcases hit with rfl | next
      · simpa [Checked,Instruction.registers,mid] using And.intro ht hx
      · exact ih x tail.2 op next

private theorem grid_fit {w : ℕ} (K U : ℕ) (x : ℚ)
    (trace : RoundedGridReply.FloorTrace w (depth K U) x) : Fits (w+1) (K:ℚ) := by
  let j := (K*(U+1)).log2
  have mid : Fits w ((2^j : ℕ) : ℚ) := trace.2.1
  have small : (2^j : ℕ) ≤ 2^w := by
    have z : ((2^j : ℕ) : ℤ) ≤ (2:ℤ)^w := by simpa using mid.1
    exact_mod_cast z
  have top : K*(U+1) < 2^(j+1) := @Nat.lt_log2_self (K*(U+1))
  apply RoundedGridReply.nat_fits
  calc
    K ≤ K*(U+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2^(j+1) := top.le
    _ ≤ 2^(w+1) := by simpa only [pow_succ] using Nat.mul_le_mul_right 2 small

private theorem cell_checked {w : ℕ} (K U : ℕ) (x : ℚ)
    (input : Fits w x)
    (trace : if x < 0 then RoundedGridReply.FloorTrace w (depth K U) ((K:ℚ)*(-x))
      else RoundedGridReply.FloorTrace w (depth K U) ((K:ℚ)*x)) :
    ∀ op ∈ (quantize K U x).code, Checked (w+1) op := by
  let B := w+1
  have le : w≤B := Nat.le_succ _
  have hx := input.widen le
  have hz : Fits B (0:ℚ) := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  intro op hit
  by_cases neg : x < 0
  · simp only [if_pos neg] at trace
    have hk := grid_fit K U _ trace
    simp only [quantize,cell,if_pos neg,List.mem_cons] at hit
    have product := (current _ trace).widen le
    rcases hit with rfl | rfl | rfl | tail
    · simpa [Checked,Instruction.registers] using And.intro hx hz
    · simpa [Checked,Instruction.registers] using And.intro hx hx.opposite
    · simpa [Checked,Instruction.registers] using And.intro hk (And.intro hx.opposite product)
    · exact descent_checked le _ _ trace op tail
  · simp only [if_neg neg] at trace
    have hk := grid_fit K U _ trace
    simp only [quantize,cell,if_neg neg,List.mem_cons] at hit
    have product := (current _ trace).widen le
    rcases hit with rfl | rfl | tail
    · simpa [Checked,Instruction.registers] using And.intro hx hz
    · simpa [Checked,Instruction.registers] using And.intro hk (And.intro hx product)
    · exact descent_checked le _ _ trace op tail

private abbrev arcs (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :=
  (netTable G (RoundedGridReply.weights hn hm b)).value

def atCell (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (i : Coordinate n m) (e : Fin G.nE) :=
  quantize (GridArcs.denominator G) (BoundedQuery.upper b) (arcs hn hm b)[number i][e]

theorem stored (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (i : Coordinate n m) (e : Fin G.nE) :
    (atCell hn hm b i e).value = (GridPricing.integerTable G (GridArcs.denominator G)
      (BoundedQuery.upper b) (arcs hn hm b))[number i][e] := by
  rw [GridPricing.integerTable_get]
  exact value ..

private def ordered {α : Type} {k : ℕ} (f : Fin k → List α) := (List.ofFn f).flatten

private theorem ordered_length {α : Type} {k : ℕ} (f : Fin k → List α) :
    (ordered f).length = ∑ i, (f i).length := by
  simp only [ordered, List.length_flatten, List.map_ofFn, Fin.sum_ofFn, Function.comp_def]

private theorem ordered_mem {α : Type} {k : ℕ} {f : Fin k → List α} {z : α}
    (hit : z ∈ ordered f) : ∃ i, z ∈ f i := by
  obtain ⟨xs,hx,hz⟩ := List.mem_flatten.mp hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨i,hz⟩

/-- The order used to initialize the two nested vectors in the quantizer. -/
def writes (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : List ℚ :=
  ordered fun i : Fin (k n m) => ordered fun e : Fin G.nE =>
    (atCell hn hm b (number.symm i) e).code.map Instruction.observed

def otherOps (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : ℕ :=
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  20+n+m+G.nE+(logCost (K*(U+1)+1)).ops+depth K U +
    ∑ i : Fin (k n m), ∑ e : Fin G.nE, (atCell hn hm b (number.symm i) e).integerOps

theorem charge (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (GridPricing.quantizedTable G (GridArcs.denominator G) (BoundedQuery.upper b) (arcs hn hm b)).ops =
      (writes hn hm b).length + otherOps hn hm b := by
  unfold GridPricing.quantizedTable
  rw [table_charge]
  simp only [writes, otherOps, ordered_length, List.length_map, atCell, Finset.sum_add_distrib]
  omega

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (visit : a ∈ ProjectionSearchBits.sites hn hm d)
    (i : Coordinate n m) (e : Fin G.nE) :
    ∀ op ∈ (atCell hn hm (ProjectionQueryBits.queryAt d a.rays) i e).code,
      ∀ z ∈ op.registers, InputPolynomial.numdenWidth z ≤ W+2 := by
  obtain ⟨w,hw,rounds⟩ := stages.outer
  have reg := (rounds d mode a visit).query
  intro op hit z hz
  exact (fits_length (cell_checked _ _ _ (reg.arc i e) (reg.quantize i e) op hit z hz)).trans (by omega)

theorem outer_write {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (visit : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ z ∈ writes hn hm (ProjectionQueryBits.queryAt d a.rays), InputPolynomial.numdenWidth z ≤ W+2 := by
  intro z hz
  obtain ⟨i,hi⟩ := ordered_mem hz
  obtain ⟨e,he⟩ := ordered_mem hi
  obtain ⟨op,hit,rfl⟩ := List.mem_map.mp he
  exact outer stages d mode a visit (number.symm i) e op hit _ op.observed_mem

/-- Uniform over every coordinate and edge of every reached query in
either capacity mode. Both operands of a failed comparison are included. -/
theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      ∀ d : Fin G.nE → ℕ, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ a ∈ ProjectionSearchBits.sites hn hm d, ∀ i e,
      ∀ op ∈ (atCell hn hm (ProjectionQueryBits.queryAt d a.rays) i e).code,
      ∀ z ∈ op.registers, InputPolynomial.numdenWidth z ≤ A*(InputPolynomial.input G c)^k := by
  obtain ⟨C,k,stages⟩ := RoundedRunBounds.original
  refine ⟨C+2,k,?_⟩
  intro n m hn hm G c d mode a visit i e op hit z hz
  have bound := outer (stages hn hm G c) d mode a visit i e op hit z hz
  have pos : 0<InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  have power := pow_pos pos k
  rw [Nat.add_mul, Nat.two_mul]
  omega

end Multiflow.DoubleClique.GridQuantizationExecution
