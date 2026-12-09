import Multiflow.Complexity.Registers.DoubleCliqueDenseReadExecution
import Multiflow.Complexity.Rounding.DoubleCliqueSupportSearchExecution

/-! Independent-column selection and dense Gram correction on the original
integer matrix. The selected slots and the values returned by the Gram
solve are themselves used to form the reported vector. -/
namespace Multiflow.DoubleClique.ReaderExecution

open Matrix KernelSnap DenseReadExecution InputPolynomial DenseColumnExecution
open Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private SignReader.extract SignReader.protectedColumns from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private expand from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
open private SignedAnchorInput.solve from Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorInput
open private SupportTableBits.Qrow SupportTableBits.Qrows from Multiflow.Complexity.Registers.DoubleCliqueSupportTableBits
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open SignedAnchorInput (basis)
variable {E d r : ℕ}

private def zeroRow (f : Fin d→ℚ) : List (Fin d) → Output Bool
  | [] => ⟨true,[]⟩
  | j::js => if f j=0 then
      let more := zeroRow f js
      ⟨more.value,f j::more.writes⟩
    else ⟨false,[f j]⟩

private theorem zeroRow_value (f : Fin d→ℚ) (js : List (Fin d)) :
    (zeroRow f js).value=true ↔ ∀ i∈js,f i=0 := by
  induction js with
  | nil => simp [zeroRow]
  | cons j js ih => by_cases z : f j=0 <;> simp [zeroRow,z,ih]

private theorem zeroRow_reads (f : Fin d→ℚ) (js : List (Fin d)) (q : ℚ)
    (hit : q∈(zeroRow f js).writes) : ∃ i∈js,q=f i := by
  induction js with
  | nil => simp [zeroRow] at hit
  | cons j js ih =>
    by_cases z : f j=0
    · simp only [zeroRow,if_pos z,List.mem_cons] at hit
      rcases hit with rfl|tail
      · exact ⟨j,List.mem_cons_self,rfl⟩
      · obtain ⟨i,inside,e⟩ := ih tail
        exact ⟨i,List.mem_cons_of_mem _ inside,e⟩
    · simp only [zeroRow,if_neg z,List.mem_singleton] at hit
      exact ⟨j,List.mem_cons_self,hit⟩

structure Layout (d : ℕ) where
  rank : ℕ
  ix : Fin rank ↪ Fin d

private def slots (s : Finset (Fin d)) : Layout d :=
  let e := s.orderIsoOfFin rfl
  let v := Vector.ofFn fun i => (e i).val
  ⟨s.card,⟨fun i => v[i.val],by simpa only [v,Vector.getElem_ofFn] using (Subtype.val_injective.comp e.injective)⟩⟩

private def stored (C : ZMatrix E d) :=
  let cells := Vector.ofFn fun i : Fin E => Vector.ofFn ((rational C) i)
  List.ofFn fun (i : Fin E) (j : Fin d) => cells[i.val][j.val]

def select (C : ZMatrix E d) : Output (Layout d) :=
  let tab := SupportSearchExecution.tableRun (RowOrder.natural d) (stored C)
  let rows := vector fun i : Fin d => zeroRow (tab.1 i) (List.finRange d)
  let pivots := Finset.univ.filter fun i : Fin d => rows.value[i]=true
  ⟨slots pivots,tab.2++rows.writes⟩

def basisLayout (C : ZMatrix E d) : Layout d := ⟨(basis C).rank,(basis C).selected⟩

theorem select_value (C : ZMatrix E d) : (select C).value=basisLayout C := by
  let T := (SupportElimination.tableWork (stored C)).value
  have sets : (Finset.univ.filter fun i : Fin d => (zeroRow (T i) (List.finRange d)).value=true) =
      Finset.univ.filter fun i : Fin d => ∀ j,T i j=0 := by
    ext i
    simp [zeroRow_value]
  simp only [select,vector_value,Fin.getElem_fin,Vector.getElem_ofFn,SupportSearchExecution.table_value]
  change slots _=_
  rw [show (Finset.univ.filter fun i : Fin d => (zeroRow (T i) (List.finRange d)).value=true)=_ from sets]
  rfl

theorem select_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) {W L : ℕ} (y : Fin E→ℚ)
    (reg : SignedAnchorInput.Solve C y L W) : ∀ v∈(select C).writes,numdenWidth v≤W := by
  let rs := List.ofFn C
  have eq : stored C = SupportTableBits.Qrows rs := (SupportTableBits.selected_table_trace C unit
    (Function.Embedding.refl (Fin E))).1
  have small : ∀ row∈rs, ∀ i, |row i|≤1 := by
    intro row hit; obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hit; exact unit e
  intro v hit
  rcases List.mem_append.mp hit with first|last
  · change v∈(SupportSearchExecution.tableRun _ (stored C)).2 at first
    rw [eq] at first
    exact (SupportSearchExecution.table_registers _ rs reg.1 v first).trans reg.2.1
  · apply vector_registers _ _ _ v last
    intro i q read
    obtain ⟨j,_,rfl⟩ := zeroRow_reads _ _ _ read
    rw [SupportSearchExecution.table_value,eq]
    have fit := SupportTableBits.table_fits rs small i j
    change numdenWidth (SupportElimination.table (SupportTableBits.Qrows rs) i j)≤W
    have len : rs.length=E := List.length_ofFn
    have part : SupportTableBits.tableBits rs.length d≤SupportTableBits.stepBits E d := by
      rw [len]; dsimp only [SupportTableBits.stepBits]; omega
    exact (InputPolynomial.fits_length fit).trans ((Nat.succ_le_succ part).trans reg.2.1)

private def directions (C : ZMatrix E d) (l : Layout d) : Matrix (Fin E) (Fin l.rank) ℚ :=
  fun e i => (rational C) e (l.ix i)

private theorem directions_basis (C : ZMatrix E d) :
    directions C (basisLayout C)=(basis C).directions := Matrix.ext fun e i => ((basis C).entry e i).symm

def expandRun (ix : Fin r↪Fin d) (u : Fin r→ℚ) : Output (Vector ℚ d) :=
  vector fun j : Fin d => sum (fun i : Fin r => if ix i=j then u i else 0) (List.finRange r)

theorem expand_value (ix : Fin r↪Fin d) (u : Fin r→ℚ) :
    (expandRun ix u).value=Vector.ofFn (expand ix u) := by
  simp only [expandRun,vector_value,sum_all];rfl

def readSelected (C : ZMatrix E d) (picked : Layout d) (y : Fin E→ℚ) : Output (Vector ℚ d) :=
  let sol := coefficientsRun (directions C picked) y
  let out := expandRun picked.ix (coordinates sol.value)
  ⟨out.value,sol.writes++out.writes⟩

def extractRun (C : ZMatrix E d) (y : Fin E→ℚ) : Output (Vector ℚ d) :=
  let picked := select C
  let out := readSelected C picked.value y
  ⟨out.value,picked.writes++out.writes⟩

theorem picked_value (C : ZMatrix E d) (y : Fin E→ℚ) :
    (readSelected C (basisLayout C) y).value=(SignReader.extract C y).value := by
  simp only [readSelected,directions_basis,coefficients_value,expand_value];rfl

theorem extract_value (C : ZMatrix E d) (y : Fin E→ℚ) : (extractRun C y).value=(SignReader.extract C y).value := by
  simp only [extractRun,select_value,picked_value]

private theorem expand_registers (ix : Fin r↪Fin d) (u : Fin r→ℚ) (W : ℕ)
    (zero : numdenWidth 0≤W) (coeff : ∀ i,numdenWidth (u i)≤W) :
    ∀ v∈(expandRun ix u).writes,numdenWidth v≤W := by
  apply vector_registers
  intro j
  let term (i : Fin r) : ℚ := if ix i=j then u i else 0
  have off : ∀ (js : List (Fin r)), (∀ i∈js,ix i≠j) → (sum term js).value=0 := by
    intro js; induction js with
    | nil => intro _;rfl
    | cons i js ih =>
      intro h
      have left := h i List.mem_cons_self
      have rest := ih fun a m => h a (List.mem_cons_of_mem _ m)
      simp [sum,term,left,rest]
  have good (js : List (Fin r)) (nodup : js.Nodup) :
      numdenWidth (sum term js).value≤W ∧ ∀ v∈(sum term js).writes,numdenWidth v≤W := by
    induction js with
    | nil => exact ⟨zero,by simp [sum]⟩
    | cons i js ih =>
      obtain ⟨absent,nd⟩ := List.nodup_cons.mp nodup
      obtain ⟨lower,writes⟩ := ih nd
      have next : numdenWidth (sum term (i::js)).value≤W := by
        by_cases hits : ix i=j
        · have none (a) (m : a∈js) : ix a≠j := fun eq => absent (ix.injective (eq.trans hits.symm) ▸ m)
          simpa only [sum,term,if_pos hits,off js none,add_zero] using coeff i
        · simpa only [sum,term,if_neg hits,zero_add] using lower
      refine ⟨next,fun v hit => ?_⟩
      rcases List.mem_append.mp hit with old|fresh
      · exact writes _ old
      · rcases List.mem_cons.mp fresh with rfl|end_
        · dsimp only [term];split <;> first | exact coeff i | exact zero
        · rw [List.mem_singleton] at end_;exact end_ ▸ next
  exact (good (List.finRange r) (List.nodup_finRange r)).2

theorem picked_registers (C : ZMatrix E d) (y : Fin E→ℚ) (L W : ℕ) (reg : SignedAnchorInput.Solve C y L W) :
    ∀ v∈(readSelected C (basisLayout C) y).writes,numdenWidth v≤W := by
  intro v hit
  simp only [readSelected,directions_basis,coefficients_value] at hit
  rcases List.mem_append.mp hit with cg|ex
  · exact coefficients_registers C y L W reg v cg
  · obtain ⟨_,room,_,_,_,_,_,_,_,_,_,coeff,_⟩ := reg
    exact expand_registers _ _ W (by simp [numdenWidth];omega) coeff v ex

theorem extract_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (y : Fin E→ℚ)
    (L W : ℕ) (input : ∀ e, Fits L (y e)) (room : SignedAnchorInput.width E d (basis C).rank L≤W) :
    ∀ v∈(extractRun C y).writes,numdenWidth v≤W := by
  have regs := SignedAnchorInput.solve C unit y L W input room
  intro v hit
  rcases List.mem_append.mp hit with choose|read
  · exact select_registers C unit y regs _ choose
  · rw [select_value] at read
    exact picked_registers C y L W regs _ read

end Multiflow.DoubleClique.ReaderExecution
