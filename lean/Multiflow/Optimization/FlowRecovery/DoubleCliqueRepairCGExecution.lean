import Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
import Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-! A sign-repair Newton step applies the normal matrix through the stored
coordinate triples. Each sparse pass unwinds from the tail of the list.
Reuse the conjugate-gradient trace, supplying both sparse passes and the
diagonal scaling as its actual matrix-product implementation. -/
namespace Multiflow.DoubleClique.RepairCGExecution

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (independent)
open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairNewtonBits RepairInputRegisters CompactTightSystem RepairExecutionWork
open InputPolynomial (numdenWidth)
open private CGWrites.allWrites CGWrites.all_length CGWrites.reads from Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
open private RecursiveInputRegisters.dot_fit RecursiveInputRegisters.step_fit from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private advanceSparse from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private RepairInputRegisters.phase_mem from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters
open private RepairTrial.independent RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private PhaseOne.swapped_near PhaseOne.extended_independent from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

variable {m r : ℕ}

/-- One product and the resulting accumulator value at the updated row,
including repeated occurrences of the same sparse entry. -/
def scanWrites (x : Vec r) : Entries m r → List ℚ
  | [] => []
  | e::es => scanWrites x es ++ [e.2.2*x[e.2.1],(multiply (e::es) x).value[e.1]]

theorem scan_length (A : Entries m r) (x : Vec r) : (scanWrites x A).length = (multiply A x).ops := by
  induction A with
  | nil => rfl
  | cons e es ih => simp only [scanWrites,List.length_append,ih,List.length_cons,List.length_nil,multiply]

private theorem scan_fits {A : Entries m r} {x : Vec r} {W : ℕ} (tr : ScanTrace A x W) :
    ∀ v∈scanWrites x A, Fits W v := by
  induction A with
  | nil => simp [scanWrites]
  | cons e es ih =>
    have tail : ScanTrace es x W :=
      ⟨fun a ha => tr.term a (List.mem_cons_of_mem _ ha),
       fun pre rest eqn => tr.suffix (e::pre) rest (congrArg (List.cons e) eqn)⟩
    intro v hv
    rcases List.mem_append.mp hv with old|new
    · exact ih tail v old
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
      rcases new with rfl|rfl
      · exact tr.term e List.mem_cons_self
      · exact tr.suffix [] _ rfl e.1

private def coords (v : Vec m) := (List.finRange m).map (coordinates v)

private def productWrites (A : Entries m r) (t : Vec m) (v : Vec r) :=
  let w := weightedImage A t v
  scanWrites v A ++ coords w ++ scanWrites w (flip A)

private theorem product_length (A : Entries m r) (t : Vec m) (v : Vec r) :
    (productWrites A t v).length=(product A (flip A) t v).ops := by
  simp only [productWrites,List.length_append,scan_length,coords,List.length_map,List.length_finRange,product] <;> rfl

def cgWrites (A : Entries m r) (z : Point m) (h : ℚ) :=
  CGWrites.allWrites (oracle A z) (productWrites A (weights z)) (rhs A z h)

theorem cg_length (A : Entries m r) (z : Point m) (h : ℚ) :
    (cgWrites A z h).length=(AlgorithmArithmeticCG.solve (oracle A z) (rhs A z h)).ops :=
  CGWrites.all_length _ _ (product_length A (weights z)) _

private abbrev Budget (m r len H k B W : ℕ) := ∀ L∈widths m r len H k B, L+1≤W

set_option maxHeartbeats 900000 in
private theorem cg_bounded {A : Entries m r} {z : Point m} {h : ℚ} {H k B W : ℕ}
    (tr : SolveTrace A z h H) (budget : Budget m r A.length H k B W) :
    ∀ v∈cgWrites A z h, numdenWidth v≤W := by
  have pay {v : ℚ} {L : ℕ} (fit : Fits L v) (mem : L∈widths m r A.length H k B) : numdenWidth v≤W :=
    (InputPolynomial.fits_length fit).trans (budget _ mem)
  apply CGWrites.reads
  · intro v seen
    exact pay (RecursiveInputRegisters.dot_fit tr.initialNorm seen) (by simp [widths])
  · intro i hi
    dsimp only
    intro live v read
    rcases read with matrix|scalar
    · obtain ⟨forward,diag,back⟩ := tr.matvec i (by omega)
      rcases List.mem_append.mp matrix with first|last
      · rcases List.mem_append.mp first with front|middle
        · exact pay (scan_fits forward v front) (by simp [widths])
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp middle
          exact pay (diag j) (by simp [widths])
      · exact pay (scan_fits back v last) (by simp [widths])
    · exact pay (RecursiveInputRegisters.step_fit (tr.active i hi live) scalar) (by simp [widths])

private def blocks (d : ℕ) (f : Fin d → List ℚ) := (List.finRange d).flatMap f

private theorem blocks_length (d k : ℕ) (f : Fin d → List ℚ) (count : ∀ j,(f j).length=k) :
    (blocks d f).length=k*d := by
  have aux (js : List (Fin d)) : (js.flatMap f).length=k*js.length := by
    induction js with
    | nil => simp
    | cons j tail ih => simp only [List.flatMap_cons,List.length_append,count,ih,List.length_cons,Nat.mul_succ]; omega
  simpa [blocks] using aux (List.finRange d)

private def residuals (z : Point m) (h : ℚ) := blocks m fun i =>
  let pair := coordinates z.x i*coordinates z.s i
  [pair,(1-h)*z.μ-pair,coordinates (residualVector z h) i]

private def dxWrites (A : Entries m r) (z : Point m) (h : ℚ) := blocks m fun i =>
  let move := movement A z h
  [coordinates (weights z) i*coordinates move.ds i,coordinates move.dx i]

/-- Two reductions of the step parameter occur in the arithmetic account.
The first supplies the residual; the second stores the new point parameter.
The other final writes add the primal and dual Newton directions. -/
def advanceWrites (A : Entries m r) (z : Point m) (h : ℚ) : List ℚ :=
  let rescale := [1-h,(1-h)*z.μ]
  let after := nextPoint A z h
  coords (weights z) ++ rescale ++ residuals z h ++ scanWrites (residualVector z h) (flip A) ++
    cgWrites A z h ++ scanWrites (solution A z h) A ++ dxWrites A z h ++
    coords after.x ++ coords after.s ++ rescale

theorem advance_length (A : Entries m r) (z : Point m) (h : ℚ) :
    (advanceWrites A z h).length=(advanceSparse A h z).ops := by
  have res : (residuals z h).length=3*m := blocks_length m 3 _ (fun _ => rfl)
  have dx : (dxWrites A z h).length=2*m := blocks_length m 2 _ (fun _ => rfl)
  simp only [advanceWrites,List.length_append,List.length_cons,List.length_nil,res,scan_length,
    cg_length,dx,coords,List.length_map,List.length_finRange]
  change _ = (2 + 6*m + (multiply (flip A) (residualVector z h)).ops +
    (AlgorithmArithmeticCG.solve (oracle A z) (rhs A z h)).ops + (multiply A (solution A z h)).ops) + 2*m+2
  omega

set_option maxHeartbeats 900000 in
theorem advance_bounded {A : Entries m r} {z : Point m} {h : ℚ} {H k B W : ℕ}
    (tr : AdvanceTrace A z h H) (budget : ∀ L∈widths m r A.length H k B,L+1≤W) :
    ∀ v∈advanceWrites A z h, numdenWidth v≤W := by
  have pay {v : ℚ} {L : ℕ} (fit : Fits L v) (mem : L∈widths m r A.length H k B) : numdenWidth v≤W :=
    (InputPolynomial.fits_length fit).trans (budget _ mem)
  have coord {x : Vec m} {L : ℕ} (fit : VectorFits x L) (room : L∈widths m r A.length H k B) :
      ∀ v∈coords x, numdenWidth v≤W := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact pay (fit j) room
  have target : ∀ v∈[1-h,(1-h)*z.μ], numdenWidth v≤W := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact pay tr.cg.preparation.factor (by simp [widths])
    · exact pay tr.cg.preparation.target (by simp [widths])
  have residual : ∀ v∈residuals z h, numdenWidth v≤W := by
    intro v hv
    obtain ⟨j,_,atRow⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl|rfl|rfl
    · exact pay (tr.cg.preparation.pair j) (by simp [widths])
    · exact pay (tr.cg.preparation.difference j) (by simp [widths])
    · exact pay (tr.cg.preparation.residual j) (by simp [widths])
  have direction : ∀ v∈dxWrites A z h, numdenWidth v≤W := by
    intro v hv
    obtain ⟨j,_,atRow⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl|rfl
    · exact pay (tr.weightedDs j) (by simp [widths])
    · exact pay (tr.dx j) (by simp [widths])
  intro v hv
  simp only [advanceWrites,List.mem_append] at hv
  rcases hv with (((((((((weight|rescale)|rs)|b)|cg)|image)|dx)|x)|s)|param)
  · exact coord tr.cg.preparation.ratio (by simp [widths]) v weight
  · exact target v rescale
  · exact residual v rs
  · exact pay (scan_fits tr.cg.rhsScan v b) (by simp [widths])
  · exact cg_bounded tr.cg budget v cg
  · exact pay (scan_fits tr.scatter v image) (by simp [widths])
  · exact direction v dx
  · exact coord tr.next.primal (by simp [widths]) v x
  · exact coord tr.next.dual (by simp [widths]) v s
  · exact target v param

variable {n t : ℕ} {G : Network n t}

/-- Each entered query starts at its own anchor. Only iterations below its
stopping index contribute a Newton advance, taken at the stored state of
`runWith` before the next affine reset. -/
def Registers (hn : 0<n) (ht : 0<t) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let M := symDim (RepairTrial.count E d)
  let f := (OptimizedPricing.RoundedGridReply.original hn ht c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let T := (CachedRepairProjection.prepare A).value
  let ratio := signRatio E d Q
  let g := (RepairComparisonGrid.setup M (RepairRounding.gridBits M ratio)).value
  ∀ q ∈ phases E Q (PhysicalRepairExecutionWork.run hn ht c).val.queries,
    let base := signAnchor E q
    ∀ j<steps M ratio,
      let z := (RepairComparisonGrid.runWith A T g base (rate M) j).value
      ∀ v∈advanceWrites A z (rate M), numdenWidth v≤W

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
theorem of_registers {hn : 0<n} {ht : 0<t} {c : Fin G.nE → ℕ} {W : ℕ}
    (known : RepairInputRegisters.Registers hn ht c W) : Registers hn ht c W := by
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let size := RepairTrial.count E d
  let M := symDim size
  let f := (OptimizedPricing.RoundedGridReply.original hn ht c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let B := signAnchorBits size (2*Q.size)
  let H := phaseInputBits M (d+size) A.length 1 B k (steps M ratio)
  have budget (L : ℕ) (mem : L∈widths M (d+size) A.length H k B) : L+1≤W := known.2.2 L mem
  have full : independent (SparseNewton.matrix A) := by
    rw [show SparseNewton.matrix A = _ from extend_matrix _]
    apply PhaseOne.extended_independent
    rw [RepairTrial.inequalities_matrix]
    exact RepairTrial.independent _
  dsimp only [Registers]
  intro q mem j live
  have seen := RepairInputRegisters.phase_mem _ _ _ _ mem
  have box (i) : |q i|≤1 := (known.1 q seen i).1
  have nz : 0<Multiflow.AlgorithmArithmetic.InitialBox.l1 (RepairWithAuxiliary.base E q) :=
    lt_of_lt_of_le (by norm_num) (RepairTrial.base_l1 (E:=E) q box).1
  have same := RepairComparisonGrid.run_value A full (signAnchor E q) (PhaseOne.swapped_near _ 16 (by norm_num) nz)
    (RepairRounding.swapped_box _ 16 (by norm_num) nz) rfl ratio j live.le
  rw [same]
  exact advance_bounded (known.2.1 q mem j live).1 budget

theorem both :
    ∃ C k : ℕ, ∀ {n t : ℕ} {G : Network n t} (hn : 0<n) (ht : 0<t) (c : Fin G.nE → ℕ),
      Registers hn ht c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn ht (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := RepairInputRegisters.both
  exact ⟨C,k,fun hn ht c => ⟨of_registers (all hn ht c).1,of_registers (all hn ht c).2⟩⟩

end Multiflow.DoubleClique.RepairCGExecution
