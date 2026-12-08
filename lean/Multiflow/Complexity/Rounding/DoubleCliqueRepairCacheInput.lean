import Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-! Before a sign-repair phase can project a rounded point, it constructs
the projection matrix one column at a time. The column order and every
partial table here are those used by the cache constructor. -/
namespace Multiflow.DoubleClique.RepairCacheInput
open Multiflow.AlgorithmArithmetic.InitialCentral Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (independent)
open CachedRepairProjectionBits RepairNewtonBits CompactTightSystem
open private unitVec from Multiflow.Complexity.Rounding.DoubleCliqueCachedRepairProjectionBits
open private build unitColumn from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
open private RepairTrial.independent from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private extended_independent from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private list_sum from Multiflow.Complexity.Rounding.DoubleCliqueRepairRegisterWidths
open private Bounded const add mul coefficients from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

/-- Budgets for reading a sparse column, applying the previous table,
forming the residual, dividing by its squared norm, and writing a new entry. -/
def widths (m r len : ℕ) : List ℕ :=
  let L := 2*len
  let a := entryBits m r L
  let y := residualBits m a L
  let n := normBits m y
  [scanBits r len 1 0, L, a, a+L, (a+L+1)*m, y, (3*y+1)*(m+1),
   n, y+n, y+(y+n), a+(y+(y+n))+1]

structure Registers {m r : ℕ} (A : SparseNewton.Entries m r) (W : ℕ) : Prop where
  sizes : ∀ t∈widths m r A.length,t+1≤W
  step : ∀ (j : Fin r) (before tail : List (Fin r)), List.finRange r=before++j::tail →
    ScanTrace A (unitVec j) (scanBits r A.length 1 0) ∧
      AddTrace (build A tail).value (unitColumn A j).value (entryBits m r (2*A.length)) (2*A.length)

local macro "close_width" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply const
    | with_reducible apply add (by assumption)
    | with_reducible apply mul)

private theorem numeric :
    ∃ C k : ℕ, ∀ E d z : ℕ,
      let m := RepairTrial.count E d
      (widths (symDim m) (d+m) (2*(3*d+2*z)+3*m)).sum+1 ≤ C*(2+E+d+z)^k := by
  let E := fun i : ℕ×ℕ×ℕ => i.1
  let d := fun i : ℕ×ℕ×ℕ => i.2.1
  let z := fun i : ℕ×ℕ×ℕ => i.2.2
  let s := fun i => 2+E i+d i+z i
  have pos (i) : 0<s i := by dsimp [s]; omega
  have hE : Bounded s E := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  have hd : Bounded s d := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  have hz : Bounded s z := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  let m := fun i => RepairTrial.count (E i) (d i)
  let M := fun i => symDim (m i)
  let r := fun i => d i+m i
  let len := fun i => 2*(3*d i+2*z i)+3*m i
  have hm : Bounded s m := by dsimp only [m,RepairTrial.count]; close_width
  have hM : Bounded s M := by dsimp only [M,symDim]; close_width
  have hr : Bounded s r := by dsimp only [r]; close_width
  have hl : Bounded s len := by dsimp only [len]; close_width
  let L := fun i => 2*len i
  have hL : Bounded s L := by dsimp only [L]; close_width
  have coeff := coefficients pos hM hr hL (const (s:=s) 0)
  let T := fun i => entryBits (M i) (r i) (L i)
  have ht : Bounded s T := by dsimp only [T,entryBits]; close_width
  let y := fun i => residualBits (M i) (T i) (L i)
  have hy : Bounded s y := by dsimp only [y,residualBits]; close_width
  have n : Bounded s (fun i => normBits (M i) (y i)) := by unfold normBits; close_width
  have scan : Bounded s (fun i => scanBits (r i) (len i) 1 0) := by unfold scanBits; close_width
  have terms : Bounded s (fun i => T i+L i) := add pos ht hL
  have dense := mul (add pos terms (const (s:=s) 1)) hM
  have dot := mul (add pos (mul (const (s:=s) 3) hy) (const (s:=s) 1))
    (add pos hM (const (s:=s) 1))
  have scaled := add pos hy n
  have prod := add pos hy scaled
  have finalWidth := add pos (add pos ht prod) (const (s:=s) 1)
  let bounds : List {f : (ℕ×ℕ×ℕ) → ℕ // Bounded s f} :=
    [⟨_,scan⟩,⟨_,hL⟩,⟨_,ht⟩,⟨_,terms⟩,⟨_,dense⟩,⟨_,hy⟩,⟨_,dot⟩,⟨_,n⟩,⟨_,scaled⟩,⟨_,prod⟩,⟨_,finalWidth⟩]
  have h := add pos (list_sum pos bounds) (const (s:=s) 1)
  obtain ⟨C,k,bound⟩ := h
  exact ⟨C,k,fun E d z => bound (E,d,z)⟩

/-- Uniform in the label: this includes the label computed on either the
original capacities or their double, and all caches built from that label. -/
theorem physical :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (G : Network n m) (c : Fin G.nE → ℕ) (f : Island.Pinned G),
      Registers (signCells (SparseCoefficients.compact hn f).cells) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,h⟩ := numeric
  refine ⟨C*100^k,2*k,?_⟩
  intro n m hn G c f
  let N := InputPolynomial.input G c
  let E := rowCount G
  let d := colCount G
  let cs := (SparseCoefficients.compact hn f).cells
  let A := signCells cs
  let S := 1+G.nV+G.nE
  have sparse := SparseCoefficients.compact_length hn f
  have shape := (CompactRepairBudget.shape G cs.length 2 sparse le_rfl).1
  change 2+E+d+cs.length≤100*S*(1+Nat.clog 2 S) at shape
  have le : S+1≤N := by dsimp [N,S,InputPolynomial.input]; omega
  have log : Nat.clog 2 S ≤ S := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have sq : 2+E+d+cs.length≤100*N^2 := by
    rw [pow_two,←Nat.mul_assoc]
    exact shape.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by omega)) (by omega))
  have length : A.length=2*(3*d+2*cs.length)+3*RepairTrial.count E d := by
    simp only [A,E,d,signCells,SparseNewton.extend_length,RepairTrial.inequalities_length]
  have bounds := h E d cs.length
  have cost : (widths (symDim (RepairTrial.count E d)) (d+RepairTrial.count E d) A.length).sum+1 ≤
      (C*100^k)*N^(2*k) := by
    rw [length]
    calc
      _ ≤ C*(2+E+d+cs.length)^k := bounds
      _ ≤ C*(100*N^2)^k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left sq k)
      _ = _ := by rw [mul_pow,←pow_mul]; ring
  have full : independent (SparseNewton.matrix A) := by
    rw [show SparseNewton.matrix A = _ from SparseNewton.extend_matrix _]
    apply extended_independent
    rw [RepairTrial.inequalities_matrix]
    exact RepairTrial.independent _
  constructor
  · intro w mem
    have part {ys : List ℕ} (h : w∈ys) : w≤ys.sum := by
      induction ys with
      | nil => contradiction
      | cons a ys ih =>
        rcases List.mem_cons.mp h with rfl | tail
        · exact Nat.le_add_right .. 
        · exact (ih tail).trans (Nat.le_add_left ..)
    exact (Nat.add_le_add_right (part mem) 1).trans cost
  · intro j before tail visit
    exact prepare_step_trace A j before tail visit full 1 (compact_phase_entries hn f)

end Multiflow.DoubleClique.RepairCacheInput
