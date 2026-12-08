import Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWrites
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Mathlib.Algebra.BigOperators.Fin

/-! The rejected mass test enters phase I with three blocks of deviations:
p, zero and -p. All three use the same normalizing scalar. Record its factors,
the quotient in each coordinate, and the resulting affine starting point. -/
namespace Multiflow.DoubleClique.RepairStartExecution

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox (l1)
open Multiflow.AlgorithmArithmeticCG (Fits)
open RepairExecutionWrites (Event)
open private bounded_append from Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWrites
open CompactTightSystem
open private PhaseOne.swapped from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private RepairNewtonBits.signBase_bits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
open private RepairInputRegisters.phase_mem from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters
open private Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

private def good (W : ℕ) (es : List Event) := ∀ e ∈ es, e.Bounded W
@[simp] private theorem good_nil (W : ℕ) : good W [] := by simp [good]
@[simp] private theorem good_cons (W : ℕ) (e : Event) (es : List Event) :
    good W (e::es) ↔ e.Bounded W ∧ good W es := by simp [good]
@[simp] private theorem good_append (W : ℕ) (xs ys : List Event) :
    good W (xs++ys) ↔ good W xs ∧ good W ys := bounded_append W xs ys

/-- The lattice absolute value compares the input with its negation. Both
are evaluated even when the input is already nonnegative. -/
private def magnitude (a : ℚ) : ℚ × List Event :=
  (max a (-a),[.write (-a),.test a (-a),.write (max a (-a))])

private theorem magnitude_value (a : ℚ) : (magnitude a).1 = |a| :=
  (abs_eq_max_neg (a:=a)).symm

/-- A chosen enumeration of the finite sum; the bounds below also cover
all partial sums in any other enumeration of the same coordinates. -/
def normRun (p : Fin M → ℚ) : List (Fin M) → ℚ × List Event
  | [] => (0,[])
  | i::is =>
    let x := magnitude (p i)
    let rest := normRun p is
    let subtotal := x.1+rest.1
    (subtotal,x.2 ++ (rest.2 ++ [.write subtotal]))

theorem norm_value (p : Fin M → ℚ) (is : List (Fin M)) :
    (normRun p is).1 = (is.map fun i => |p i|).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [normRun,magnitude_value,ih,List.map_cons,List.sum_cons]

private theorem norm_full (p : Fin M → ℚ) : (normRun p (List.finRange M)).1 = l1 p :=
  (norm_value p _).trans (Fin.sum_univ_def (fun i => |p i|)).symm

private theorem magnitude_good {a : ℚ} {W : ℕ} (ha : Fits W a) : good W (magnitude a).2 := by
  have selected : Fits W (max a (-a)) := by
    rcases le_total a (-a) with h|h
    · simpa only [max_eq_right h] using ha.opposite
    · simpa only [max_eq_left h] using ha
  simpa only [magnitude,good_cons,good_nil,and_true,Event.Bounded] using
    (show Fits W (-a) ∧ (Fits W a ∧ Fits W (-a)) ∧ Fits W (max a (-a)) from
      ⟨ha.opposite,⟨ha,ha.opposite⟩,selected⟩)

private theorem norm_good (p : Fin M → ℚ) {W : ℕ} (hp : ∀ i, Fits W (p i))
    (subsumFits : ∀ is : List (Fin M), is.length≤M → Fits W ((is.map fun i => |p i|).sum))
    (is : List (Fin M)) (len : is.length ≤ M) : good W (normRun p is).2 := by
  induction is with
  | nil => exact good_nil _
  | cons i is ih =>
    have sum := subsumFits (i::is) len
    simp only [List.map_cons,List.sum_cons] at sum
    have tail : is.length≤M := (Nat.le_succ _).trans len
    simpa only [normRun,good_append,good_cons,good_nil,and_true,magnitude_value,norm_value,Event.Bounded]
      using (show good W (magnitude (p i)).2 ∧ good W (normRun p is).2 ∧
        Fits W (|p i|+(is.map fun j => |p j|).sum) from ⟨magnitude_good (hp i),ih tail,sum⟩)

private def deviationReads (p : Fin M → ℚ) : Fin (symDim M) → List Event :=
  Fin.addCases (fun j => [.write (p j)])
    (Fin.addCases (fun _ => [.write 0]) (fun j => [.write (p j),.write (-p j)]))

private theorem deviation_good (p : Fin M → ℚ) {W : ℕ} (hp : ∀ i, Fits W (p i)) (j : Fin (symDim M)) :
    Fits W (deviation p j) ∧ good W (deviationReads p j) := by
  have zero := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le W)
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) j
  · simp only [deviation,deviationReads,Fin.addCases_left,good_cons,good_nil,and_true,Event.Bounded]
    exact ⟨hp i,hp i⟩
  · simp only [deviation,deviationReads,Fin.addCases_right,Fin.addCases_left,good_cons,good_nil,and_true,Event.Bounded]
    exact ⟨zero,zero⟩
  · simp only [deviation,deviationReads,Fin.addCases_right,good_cons,good_nil,and_true,Event.Bounded]
    exact ⟨(hp i).opposite,hp i,(hp i).opposite⟩

private def coordinate (p : Fin M → ℚ) (den : ℚ) (i : Fin (symDim M)) : ℚ × List Event :=
  let q := deviation p i / den
  let out := 2/3 + q
  (out,deviationReads p i ++ [.write q,.write out])

/-- The value and the rational registers are built using the same
normalization and coordinate evaluations. No arithmetic count is assumed. -/
def build (p : Fin M → ℚ) : Point (symDim M) × List Event :=
  let norm := normRun p (List.finRange M)
  let scale : ℚ := 2*16
  let den := scale*norm.1
  let coords := Vector.ofFn (coordinate p den)
  (⟨Vector.replicate _ (2/3),coords.map Prod.fst,4/9⟩,
    norm.2 ++ ([.write scale,.write den,.write (2/3),.write (4/9)] ++
      (List.finRange (symDim M)).flatMap (fun i => coords[i].2)))

theorem build_value (p : Fin M → ℚ) : (build p).1 = PhaseOne.swapped p 16 := by
  have table : (Vector.ofFn (coordinate p ((2*(16:ℚ))*l1 p))).map Prod.fst =
      Vector.ofFn (fun i : Fin (symDim M) => 2/3 + deviation p i / ((2*(16:ℚ))*l1 p)) := by
    apply Vector.ext
    intro i hi
    simp [coordinate,Vector.getElem_map,Vector.getElem_ofFn]
  simp only [build,PhaseOne.swapped,start,norm_full,table]

/-- The quotient is a separate event before the addition, including in the
middle block, where its numerator is zero. -/
theorem quotient_written (p : Fin M → ℚ) (j : Fin (symDim M)) :
    Event.write (deviation p j / ((2*(16:ℚ))*l1 p)) ∈ (build p).2 := by
  simp only [build,norm_full,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta]
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_finRange _,?_⟩
  simp only [Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,norm_full,coordinate]
  exact List.mem_append_right _ List.mem_cons_self

/-- Local normalizer and all three coordinate blocks, using the observed
guard's bound for every subsum of the one-norm and for the full norm. -/
theorem build_bounded (p : Fin M → ℚ) {W : ℕ} (hp : ∀ i,Fits W (p i))
    (subsumFits : ∀ is : List (Fin M), is.length≤M → Fits W ((is.map fun i => |p i|).sum))
    (norm : Fits W (l1 p)) : ∀ e ∈ (build p).2, e.Bounded (2*W+9) := by
  let U := 2*W+9
  have room : W≤U := by dsimp [U];omega
  have scale : Fits 5 (2*(16:ℚ)) := by norm_num [Fits]
  have den := scale.product norm
  have third : Fits 3 (2/3:ℚ) := by norm_num [Fits]
  have mu : Fits 4 (4/9:ℚ) := by norm_num [Fits]
  have many : good U (normRun p (List.finRange M)).2 :=
    norm_good p (fun i => (hp i).widen room) (fun is len => (subsumFits is len).widen room) _
      (List.length_finRange (n:=M)).le
  change good U (build p).2
  simp only [build,norm_full,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,good_append,good_cons,good_nil,and_true,Event.Bounded]
  refine ⟨many,⟨scale.widen (by dsimp [U];omega),den.widen (by dsimp [U];omega),
    third.widen (by dsimp [U];omega),mu.widen (by dsimp [U];omega)⟩,?_⟩
  intro e mem
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
  obtain ⟨dv,_⟩ := deviation_good p hp j
  have args := (deviation_good p (fun i => (hp i).widen room) j).2
  have q := dv.quotient den
  have output := third.addends q
  have ok : good U (coordinate p ((2*(16:ℚ))*l1 p) j).2 := by
    simp only [coordinate,good_append,good_cons,good_nil,and_true,Event.Bounded]
    exact ⟨args,q.widen (by dsimp [U];omega),output.widen (by dsimp [U];omega)⟩
  exact ok e hj

/-- Only queries for which the actual initial mass guard failed occur here.
For either choice of input capacities, the recorded start is the one feeding
the affine Newton iterations and every operand/write uses the original budget. -/
theorem entered {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (q : Fin (colCount G) → ℚ)
    (mem : q ∈ RepairExecutionWork.phases (rowCount G)
      (RepairSchedule.precision (rowCount G) (colCount G) 2)
      (PhysicalRepairExecutionWork.run hn hm d).val.queries) :
    let p := RepairWithAuxiliary.base (rowCount G) q
    (build p).1 = RepairNewtonBits.signAnchor (rowCount G) q ∧ 0 < (2*(16:ℚ))*l1 p ∧
      (∀ j, InputPolynomial.numdenWidth (deviation p j / ((2*(16:ℚ))*l1 p)) ≤ 2*W+10) ∧
      ∀ e ∈ (build p).2, e.Bounded (2*W+9) := by
  have inQueries := RepairInputRegisters.phase_mem _ _ _ _ mem
  obtain ⟨w,hw,reg⟩ := stages.repair
  have queries := (reg d mode).1 q inQueries
  have cap (i) : Fits W (q i) := by
    have sz := (queries i).2.trans hw
    exact Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left ..).trans sz)
      ((le_max_right ..).trans sz)
  have guard := stages.guard d mode q inQueries
  let p := RepairWithAuxiliary.base (rowCount G) q
  have bound := build_bounded p (RepairNewtonBits.signBase_bits q cap)
    (fun is len => (guard.prefixSums is len).2) guard.norm
  have pos : 0<l1 p := lt_of_lt_of_le (by norm_num : (0:ℚ)<1)
    (RepairTrial.base_l1 (E:=rowCount G) q (fun i => (queries i).1)).1
  exact ⟨build_value _,mul_pos (by norm_num) pos,
    fun j => fits_length (bound _ (quotient_written p j)),bound⟩

end Multiflow.DoubleClique.RepairStartExecution
