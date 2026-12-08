import Multiflow.Complexity.Rounding.DoubleCliqueSignMeshExecution
import Multiflow.Optimization.Rounding.DoubleCliqueRepairStartExecution

/-! The auxiliary phase returns to sign repair by reading two actual dual
coordinates, subtracting them, and multiplying by the original input norm. -/
namespace Multiflow.DoubleClique.RepairDecodeExecution

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox (l1 mass)
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton (Entries matrix)
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (steps)
open DenseReadExecution RepairNewtonBits
open private RepairComparisonGrid.decoded from Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid
open private PhaseOne.left PhaseOne.mid PhaseOne.recovered PhaseOne.scale from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private RepairStartExecution.norm_full RepairStartExecution.norm_good from Multiflow.Optimization.Rounding.DoubleCliqueRepairStartExecution
open private RepairNewtonBits.signBase_bits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
open private RepairTrial.independent RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private RepairNewtonBits.answer_mono from Multiflow.Complexity.Rounding.DoubleCliqueRepairTrialPointBits
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {E d m : ℕ}

structure Receipt (m : ℕ) where
  value : Vector ℚ m
  norm : List RepairExecutionWrites.Event
  writes : List ℚ

def run (p : Fin m→ℚ) (z : Point (symDim m)) : Receipt m :=
  let norm := RepairStartExecution.normRun p (List.finRange m)
  let twice := 2*(16:ℚ)
  let factor := twice*norm.1
  let out := vector fun i : Fin m =>
    let l := coordinates z.s (PhaseOne.left i)
    let m := coordinates z.s (PhaseOne.mid i)
    let diff := l-m
    let y := factor*diff
    ⟨y,[l,m,diff,y]⟩
  ⟨out.value,norm.2,[twice,norm.1,factor]++out.writes⟩

theorem value (p : Fin m→ℚ) (z : Point (symDim m)) : coordinates (run p z).value = PhaseOne.recovered p 16 z := by
  funext i
  simp [run,vector_value,RepairStartExecution.norm_full,PhaseOne.recovered,PhaseOne.scale,coordinates]

def Receipt.Bounded (run : Receipt m) (W : ℕ) : Prop :=
  (∀ e∈run.norm,e.Bounded W) ∧ ∀ v∈run.writes,Fits W v

theorem bounded (p : Fin m→ℚ) (z : Point (symDim m)) {P B W : ℕ}
    (inputs : ∀ i, Fits P (p i)) (state : ∀ i,Fits B (coordinates z.s i))
    (room : P+(5+(P+1)*m+(B+B+1))≤W) : (run p z).Bounded W := by
  have ab (i) : Fits P |p i| := by
    rcases le_total 0 (p i) with h|h
    · simpa only [abs_of_nonneg h] using inputs i
    · simpa only [abs_of_nonpos h] using (inputs i).opposite
  have massFit : Fits ((P+1)*m) (l1 p) := Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ ab
  have twice : Fits 5 (2*(16:ℚ)) := by norm_num [Fits]
  have factor := Fits.product twice massFit
  refine ⟨RepairStartExecution.norm_good p (fun i => (inputs i).widen (by omega)) ?_ _ (List.length_finRange.le),?_⟩
  · intro is len
    have le := Nat.mul_le_mul_left (P+1) len
    exact (Fits.listSum is _ P (fun i _ => ab i)).widen (by omega)
  · intro v hit
    simp only [run,RepairStartExecution.norm_full] at hit
    rcases List.mem_append.mp hit with start|out
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at start
      rcases start with rfl|rfl|rfl
      · exact twice.widen (by omega)
      · exact massFit.widen (by omega)
      · exact factor.widen (by omega)
    · apply vector_registers _ _ _ v out
      intro i v hit
      let l := coordinates z.s (PhaseOne.left i)
      let m' := coordinates z.s (PhaseOne.mid i)
      have diff : Fits (B+B+1) (l-m') := by simpa only [sub_eq_add_neg] using Fits.addends (state _) (state _).opposite
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl|rfl|rfl
      · exact (state _).widen (by omega)
      · exact (state _).widen (by omega)
      · exact diff.widen (by omega)
      · exact (Fits.product factor diff).widen (by omega)

def atQuery (cells : Entries E d) (q : Fin d→ℚ) (Q : ℕ) :=
  let A := RepairTrial.inequalities cells
  let p := RepairWithAuxiliary.base E q
  run p (RepairComparisonGrid.phase A p 16 (RepairWithAuxiliary.tolerance E d Q)).value

private theorem point_witness {r : ℕ} {A : Matrix (Fin m) (Fin r) ℚ} {p y : Fin m→ℚ}
    {δ : ℚ} (h : ∃ z,y=p+A.mulVec z) (e : mass y≤δ*l1 p) :
    ∃ a b, (Multiflow.AlgorithmArithmetic.InitialBox.AuxiliaryAnswer.point y h e :
      Multiflow.AlgorithmArithmetic.InitialBox.AuxiliaryAnswer A p δ)=.point y a b := ⟨h,e,rfl⟩

theorem on_return (cells : Entries E d) (q : Fin d→ℚ) (Q : ℕ) (pos : 0<Q)
    (box : ∀ i,|q i|≤1) (can) (entered : ¬mass (RepairWithAuxiliary.base E q)≤
      RepairWithAuxiliary.tolerance E d Q*l1 (RepairWithAuxiliary.base E q)) :
    ∃ aff err, RepairComparisonGrid.repairAuxiliary cells q Q pos box can =
      .point (coordinates (atQuery cells q Q).value) aff err := by
  simp only [atQuery,value]
  unfold RepairComparisonGrid.repairAuxiliary RepairComparisonGrid.feasibleAnswer
  dsimp only
  rw [dif_neg entered]
  apply point_witness

theorem registers (cells : Entries E d) (H : ℕ) (mat : EntryFits cells H) (M : ℕ) (q : Fin d→ℚ)
    (pos : 0<RepairSchedule.precision E d M) (box : ∀ i,|q i|≤1)
    (qden : ∀ i,(q i).den ∣ RepairSchedule.precision E d M) :
    (atQuery cells q (RepairSchedule.precision E d M)).Bounded (graphTrialBits E d cells.length H M) := by
  let Q := RepairSchedule.precision E d M
  let S := RepairSchedule.size E d
  let T := RepairSchedule.logarithm E d M
  let P := 400*S*T+1
  let m := RepairTrial.count E d
  let A := RepairTrial.inequalities cells
  let p := RepairWithAuxiliary.base E q
  let k := RepairRounding.gridBits (symDim m) (signRatio E d Q)
  let N := steps (symDim m) (signRatio E d Q)
  let B := phaseInputBits (symDim m) (d+m) (2*(3*d+2*cells.length)+3*m) (max 1 H) (signAnchorBits m P) k N
  obtain ⟨qle,kle,nle⟩ := compact_sign_parameters E d M
  change Q.size≤P at qle
  change k≤12+3*(symDim m+1).size+840*S*T at kle
  change N≤126000*S*(S.sqrt+1)*T at nle
  have qb (i) : Fits P (q i) := by
    have fd := (Nat.le_of_dvd pos (qden i)).trans (Nat.lt_size_self Q).le
    have mag : |q i|≤(2:ℚ)^0 := by simpa only [pow_zero] using box i
    exact (RepairStateBits.fits_of_height fd mag).widen (by omega)
  have full : Multiflow.AlgorithmArithmetic.InitialBox.Projection.independent (matrix A) := by
    rw [show matrix A=_ from RepairTrial.inequalities_matrix cells];exact RepairTrial.independent _
  have nz : 0<l1 p := lt_of_lt_of_le (by norm_num) (RepairTrial.base_l1 (E:=E) q box).1
  have finish := phaseEnd_fits cells q Q H P mat box qb
  change (run p (RepairComparisonGrid.phase A p 16 (RepairWithAuxiliary.tolerance E d Q)).value).Bounded _
  rw [RepairComparisonGrid.phase_value A full _ _ _ (by norm_num) nz]
  apply bounded _ _ (RepairNewtonBits.signBase_bits q qb) finish.dual
  change answerBits E d cells.length H P k N≤answerBits E d cells.length H P _ _+P+4
  have le := RepairNewtonBits.answer_mono E d cells.length H P kle nle
  exact le.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

open CompactTightSystem
open private SignExecutionSpine.tab from Multiflow.Complexity.Rounding.DoubleCliqueSignExecutionSpine
open private SignCorrectionTrace.query_den from Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionTrace
variable {n : ℕ} {G : Network n m}

/-- Every decode belongs to a call that failed the base-point guard. Both
the observed endpoint and its width refer to that call on its own sparse
system; a guard that succeeds has no dual-point decode. -/
def AtInput (hn : 0<n) (hm : 0<m) (t : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let cells := RepairLoopExecution.cells hn hm t
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  ∀ q∈RepairLoopExecution.calls hn hm t,
    let out := atQuery cells q Q
    (∃ U≤W,out.Bounded U) ∧ ∃ box can aff err,
      RepairComparisonGrid.repairAuxiliary cells q Q (RepairSchedule.precision_pos E d 2) box can =
        .point (coordinates out.value) aff err

theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      AtInput hn hm t (A*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,cap⟩ := SignExecutionSpine.trial_width
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t q hit
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let r := SignExecutionSpine.run hn hm t
  let T := SignExecutionSpine.tab hn hm t
  let f := (OptimizedPricing.RoundedGridReply.original hn hm t).1.val
  change q∈(PhysicalRepairExecutionWork.run hn hm t).val.queries.flatMap (RepairExecutionWork.entered E Q) at hit
  obtain ⟨prev,mem,used⟩ := List.mem_flatMap.mp hit
  by_cases cheap : mass (RepairWithAuxiliary.base E prev)≤RepairWithAuxiliary.tolerance E d Q*l1 (RepairWithAuxiliary.base E prev)
  · change q ∈ (if _ then [] else [prev]) at used
    rw [if_pos cheap] at used
    contradiction
  have eq : q=prev := by
    change q ∈ (if _ then [] else [prev]) at used
    rw [if_neg cheap] at used
    simpa only [List.mem_singleton] using used
  subst prev
  have fs := (PhysicalRepairExecutionWork.run hn hm t).val.origin q mem
  rw [← r.called] at mem
  obtain ⟨box,can,_⟩ := SignExecutionSpine.trial_reads hn hm t le_rfl q mem
  obtain ⟨I,a,rfl⟩ := fs
  have bound := registers T.cells 0 (RepairNewtonBits.compact_entries hn f) 2 _
    (RepairSchedule.precision_pos E d 2) box (fun i => SignCorrectionTrace.query_den _ _ _ i)
  have grow : 2+G.nV+G.nE ≤ InputPolynomial.input G c := by unfold InputPolynomial.input;omega
  exact ⟨⟨_,(cap hn hm G t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow k)),bound⟩,
    ⟨box,r.same ▸ can,on_return T.cells _ Q (RepairSchedule.precision_pos E d 2) box (r.same ▸ can) cheap⟩⟩

end Multiflow.DoubleClique.RepairDecodeExecution
