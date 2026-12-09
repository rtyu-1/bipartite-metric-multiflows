import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairCGExecution
import Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWrites

/-! Follow the compact recovery loop from its base point. One iteration
uses the point stored by the preceding reset, makes a sparse Newton step,
and immediately resets both displacements. The counters and the register
bound therefore apply to the same sequence of points. -/
namespace Multiflow.DoubleClique.RepairLoopExecution

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Table)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairComparisonGrid (Grid runWith)
open RepairNewtonBits CompactTightSystem
open private advanceSparse from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne

variable {n m : ℕ} {G : Network n m}

def events (A : SparseNewton.Entries M r) (T : Table M) (g : Grid)
    (base : Point M) (h : ℚ) : ℕ → List ℚ
  | 0 => []
  | j+1 =>
    let state := (runWith A T g base h j).value
    let trial := (advanceSparse A h state).value
    events A T g base h j ++ RepairCGExecution.advanceWrites A state h ++
      RepairExecutionWrites.resetWrites g T base trial

theorem events_length (A : SparseNewton.Entries M r) (T : Table M) (g : Grid)
    (base : Point M) (h : ℚ) (N : ℕ) :
    (events A T g base h N).length = (runWith A T g base h N).ops := by
  induction N with
  | zero => rfl
  | succ j ih =>
    simp only [events, List.length_append, ih, RepairCGExecution.advance_length,
      RepairExecutionWrites.resetWrites_length]
    rfl

private theorem all_events (A : SparseNewton.Entries M r) (T : Table M) (g : Grid)
    (base : Point M) (h : ℚ) (N W : ℕ)
    (advance : ∀ j<N, let s := (runWith A T g base h j).value
      ∀ v∈RepairCGExecution.advanceWrites A s h, InputPolynomial.numdenWidth v≤W)
    (reset : ∀ j<N, let s := (runWith A T g base h j).value
      ∀ v∈RepairExecutionWrites.resetWrites g T base (advanceSparse A h s).value,
        InputPolynomial.numdenWidth v≤W) :
    ∀ v∈events A T g base h N, InputPolynomial.numdenWidth v≤W := by
  induction N with
  | zero => simp [events]
  | succ j ih =>
    intro v mem
    rcases List.mem_append.mp mem with first | last
    · rcases List.mem_append.mp first with prev | one
      · exact ih (fun i hi => advance i (by omega)) (fun i hi => reset i (by omega)) v prev
      · exact advance j (by omega) v one
    · exact reset j (by omega) v last

private abbrev precision (G : Network n m) :=
  RepairSchedule.precision (rowCount G) (colCount G) 2

def cells (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :=
  (SparseCoefficients.compact hn (OptimizedPricing.RoundedGridReply.original hn hm d).1.val).cells

def calls (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :=
  RepairExecutionWork.phases (rowCount G) (precision G) (PhysicalRepairExecutionWork.run hn hm d).val.queries

def phaseEvents (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) (q : Fin (colCount G) → ℚ) : List ℚ :=
  let A := signCells (cells hn hm d)
  let M := symDim (RepairTrial.count (rowCount G) (colCount G))
  let ratio := signRatio (rowCount G) (colCount G) (precision G)
  let grid := RepairComparisonGrid.setup M (RepairRounding.gridBits M ratio)
  events A (CachedRepairProjection.prepare A).value grid.value (signAnchor (rowCount G) q)
    (rate M) (steps M ratio)

/-- The cache and grid are prepared once on entering each nontrivial
phase. Their setup charge is separate from the actual iteration count. -/
def setupOps (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : ℕ :=
  let A := signCells (cells hn hm d)
  let M := symDim (RepairTrial.count (rowCount G) (colCount G))
  let ratio := signRatio (rowCount G) (colCount G) (precision G)
  (CachedRepairProjection.prepare A).ops +
    (RepairComparisonGrid.setup M (RepairRounding.gridBits M ratio)).ops

theorem phase_charge (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) (q : Fin (colCount G) → ℚ) :
    (CachedRepairBudget.signPhase (cells hn hm d) q 2).ops =
      setupOps hn hm d + (phaseEvents hn hm d q).length := by
  unfold phaseEvents
  rw [events_length]
  rfl

/-- The repair receipt omits phases whose guard accepts the base point.
The total loop trace concatenates just the remaining queries in call order. -/
def writes (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : List ℚ :=
  (calls hn hm d).flatMap (phaseEvents hn hm d)

theorem charge (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    ((calls hn hm d).map fun q => (CachedRepairBudget.signPhase (cells hn hm d) q 2).ops).sum =
      (calls hn hm d).length * setupOps hn hm d + (writes hn hm d).length := by
  unfold writes
  induction calls hn hm d with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,
      Nat.succ_mul,ih]
    rw [phase_charge]
    omega

theorem length_bound (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (writes hn hm d).length ≤ 3000000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^7 := by
  have total := (PhysicalRepairExecutionWork.actual_phase_work hn hm d).2.2.2.2
  have used := charge hn hm d
  change ((calls hn hm d).map fun q => (CachedRepairBudget.signPhase (cells hn hm d) q 2).ops).sum ≤ _ at total
  rw [used] at total
  exact (Nat.le_add_left _ _).trans total

private theorem phase_width {hn : 0<n} {hm : 0<m} {d : Fin G.nE → ℕ} {W : ℕ}
    (known : RepairInputRegisters.Registers hn hm d W) (q : Fin (colCount G) → ℚ)
    (entered : q∈calls hn hm d) :
    ∀ v ∈ phaseEvents hn hm d q, InputPolynomial.numdenWidth v ≤ 3*W+1 := by
  apply all_events
  · intro j live
    dsimp only
    intro v hv
    exact (RepairCGExecution.of_registers known q entered j live v hv).trans (by omega)
  · intro j live
    dsimp only
    intro v hv
    exact RepairExecutionWrites.resetWrites_width
      (RepairExecutionWrites.resets_of_registers known q entered j live) v hv

/-- One polynomial is chosen on the original input before the grid choice,
the sign tests or the first Newton iteration. It bounds every entry of
the joined iteration trace over all phases that the repair solver enters. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      ∀ d : Fin G.nE → ℕ, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ v ∈ writes hn hm d, InputPolynomial.numdenWidth v ≤ C*(InputPolynomial.input G c)^k := by
  obtain ⟨A,k,bounds⟩ := RepairInputRegisters.both
  refine ⟨3*A+1,k,?_⟩
  intro n m G hn hm c d mode v mem
  obtain ⟨q,entered,hit⟩ := List.mem_flatMap.mp mem
  have known : RepairInputRegisters.Registers hn hm d (A*(InputPolynomial.input G c)^k) := by
    exact mode.elim (fun eq => eq.symm ▸ (bounds hn hm c).1)
      (fun eq => eq.symm ▸ (bounds hn hm c).2)
  have h := phase_width known q entered v hit
  have pos : 0<InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  have hp := pow_pos pos k
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

end Multiflow.DoubleClique.RepairLoopExecution
