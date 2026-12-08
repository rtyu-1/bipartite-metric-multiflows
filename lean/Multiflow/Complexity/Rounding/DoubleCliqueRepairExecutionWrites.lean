import Multiflow.Complexity.Rounding.DoubleCliqueRepairResetWrites

/-! Each coordinate of the primal and dual displacements passes through a
comparison-grid search. Instrument that search, including the arithmetic
after a successful digit test. Erasing the trace gives the production
result and its length is exactly the charge of the production routine. -/
namespace Multiflow.DoubleClique.RepairExecutionWrites

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairComparisonGrid (Grid setup roundCell runWith)
open RepairComparisonGridBits (SearchFits CellTrace cellBits)
open RepairNewtonBits RepairInputRegisters RepairExecutionWork CompactTightSystem
open private RawStepWork.descend from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
variable {n m : ℕ} {G : Network n m}

/-- A comparison reads two operands. An arithmetic instruction records the
value it writes; the accepted digit is added back on return from recursion. -/
inductive Event where
  | test (digit argument : ℚ)
  | write (value : ℚ)

def Event.Bounded (W : ℕ) : Event → Prop
  | .test t x => Fits W t ∧ Fits W x
  | .write x => Fits W x

private def bounded (W : ℕ) (events : List Event) : Prop :=
  ∀ e ∈ events, e.Bounded W

@[simp] private theorem bounded_nil (W : ℕ) : bounded W [] := by
  simp [bounded]

@[simp] private theorem bounded_cons (W : ℕ) (e : Event) (es : List Event) :
    bounded W (e::es) ↔ e.Bounded W ∧ bounded W es := by
  simp [bounded]

@[simp] private theorem bounded_append (W : ℕ) (a b : List Event) :
    bounded W (a++b) ↔ bounded W a ∧ bounded W b := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨left, right⟩ e he
    exact (List.mem_append.mp he).elim (left e) (right e)

/-- A skipped digit performs just its test. An accepted digit subtracts
before the recursive call and adds to the returned integer afterwards. -/
def digits : List ℕ → ℚ → ℕ × List Event
  | [], _ => (0, [])
  | t::ts, x =>
    if (t:ℚ) ≤ x then
      let reduced := x-t
      let tail := digits ts reduced
      let value := t+tail.1
      (value, .test t x :: .write reduced :: (tail.2 ++ [.write (value:ℚ)]))
    else
      let tail := digits ts x
      (tail.1, .test t x :: tail.2)

private theorem digits_spec (ts : List ℕ) (x : ℚ) :
    (digits ts x).1 = (RawStepWork.descend ts x).1 ∧
      (digits ts x).2.length = (RawStepWork.descend ts x).2 := by
  induction ts generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    by_cases h : (t:ℚ) ≤ x
    · obtain ⟨v,len⟩ := ih (x-t)
      simp [digits,RawStepWork.descend,h,v,len]
    · obtain ⟨v,len⟩ := ih x
      simp [digits,RawStepWork.descend,h,v,len]

private theorem digits_bounded (ts : List ℕ) (x : ℚ) (W : ℕ)
    (h : SearchFits W ts x) : bounded W (digits ts x).2 := by
  induction ts generalizing x with
  | nil => simp [digits]
  | cons t ts ih =>
    by_cases take : (t:ℚ) ≤ x
    · simp only [SearchFits,if_pos take] at h
      obtain ⟨hx,ht,reduced,returned,tail⟩ := h
      simpa [digits,take,Event.Bounded,(digits_spec ts (x-t)).1] using
        (show (Fits W (t:ℚ) ∧ Fits W x) ∧ Fits W (x-t) ∧
          bounded W (digits ts (x-t)).2 ∧ Fits W ((t+(RawStepWork.descend ts (x-t)).1:ℕ):ℚ) from
            ⟨⟨ht,hx⟩,reduced,ih _ tail,returned⟩)
    · simp only [SearchFits,if_neg take] at h
      simpa [digits,take,Event.Bounded] using
        (show (Fits W (t:ℚ) ∧ Fits W x) ∧ bounded W (digits ts x).2 from ⟨⟨h.2.1,h.1⟩,ih _ h.2.2⟩)

/-- The instrumented coordinate routine returns the grid value from its
own digit search. It uses neither the production output nor its charge. -/
def cell (g : Grid) (x : ℚ) : ℚ × List Event :=
  let translated := x+g.shift
  let scaled := translated*g.scale
  let found := digits g.digits scaled
  let quotient := (found.1:ℚ)/g.scale
  let out := quotient-g.shift
  (out, .write translated :: .write scaled :: (found.2 ++ [.write quotient, .write out]))

theorem cell_spec (g : Grid) (x : ℚ) :
    (cell g x).1 = (roundCell g x).value ∧ (cell g x).2.length = (roundCell g x).ops := by
  obtain ⟨v,len⟩ := digits_spec g.digits ((x+g.shift)*g.scale)
  simp [cell,roundCell,v,len]

private theorem cell_bounded (M k : ℕ) (x : ℚ) (B : ℕ) (h : CellTrace M k x B) :
    bounded B (cell (setup M k).value x).2 := by
  let g := (setup M k).value
  let u := (x+g.shift)*g.scale
  have fired := digits_bounded g.digits u B h.search
  have v := (digits_spec g.digits u).1
  have final : Fits B (((RawStepWork.descend g.digits u).1:ℚ)/g.scale-g.shift) := h.final
  change bounded B (.write (x+g.shift) :: .write u ::
    ((digits g.digits u).2 ++ [.write (((digits g.digits u).1:ℚ)/g.scale),
      .write (((digits g.digits u).1:ℚ)/g.scale-g.shift)]))
  simpa only [bounded_cons,bounded_append,bounded_nil,and_true,Event.Bounded,v] using
    (show Fits B (x+g.shift) ∧ Fits B u ∧ bounded B (digits g.digits u).2 ∧
      Fits B (((RawStepWork.descend g.digits u).1:ℚ)/g.scale) ∧
        Fits B (((RawStepWork.descend g.digits u).1:ℚ)/g.scale-g.shift) from
          ⟨h.translate,h.product,fired,h.quotient,final⟩)

/-- Exact results and charges for the coordinate trace, with a bound on
every tested operand and written value, including the integer digit sums. -/
def Coordinate (g : Grid) (x : ℚ) (W : ℕ) : Prop :=
  (cell g x).1 = (roundCell g x).value ∧
  (cell g x).2.length = (roundCell g x).ops ∧
  Fits W x ∧ Fits W (g.shift:ℚ) ∧ Fits W (g.scale:ℚ) ∧
  Fits W ((digits g.digits ((x+g.shift)*g.scale)).1:ℚ) ∧
  ∀ e ∈ (cell g x).2, e.Bounded W

private theorem coordinate (M k : ℕ) (x : ℚ) (L W : ℕ)
    (h : CellTrace M k x L) (le : L≤W) : Coordinate (setup M k).value x W := by
  let g := (setup M k).value
  have integral : Fits L ((digits g.digits ((x+g.shift)*g.scale)).1:ℚ) := by
    rw [(digits_spec g.digits ((x+g.shift)*g.scale)).1]
    exact h.integer
  refine ⟨(cell_spec _ _).1,(cell_spec _ _).2,h.input.widen le,h.shift.widen le,
    h.scale.widen le,integral.widen le,?_⟩
  intro e mem
  have ok := cell_bounded M k x L h e mem
  cases e with
  | test t x => exact ⟨ok.1.widen le,ok.2.widen le⟩
  | write x => exact ok.widen le

/-- Both coordinate tables for every entered phase, at the actual state
immediately after the sparse Newton advance and before projection. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let M := symDim (RepairTrial.count E d)
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let T := (CachedRepairProjection.prepare A).value
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let g := (setup M k).value
  ∀ q ∈ phases E Q (PhysicalRepairExecutionWork.run hn hm c).val.queries,
    let base := signAnchor E q
    ∀ j<steps M ratio,
      let state := (runWith A T g base (rate M) j).value
      let trial := nextPoint A state (rate M)
      ∀ i : Fin M, Coordinate g (trial.x[i]-base.x[i]) W ∧ Coordinate g (trial.s[i]-base.s[i]) W

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem of_registers {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (known : RepairInputRegisters.Registers hn hm c W) : Registers hn hm c W := by
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let B := signAnchorBits m (2*Q.size)
  let H := phaseInputBits M (d+m) A.length 1 B k (steps M ratio)
  let Z := readoutBits M (d+m) A.length H
  let L := cellBits M k (Z+B+1)
  have budget (b : ℕ) (mem : b ∈ widths M (d+m) A.length H k B) : b+1≤W := known.2.2 b mem
  have cap : L≤W := Nat.le_trans (Nat.le_succ _) (budget L (by simp [L,Z,widths]))
  dsimp only [Registers]
  intro q mem j live i
  have tr := (known.2.1 q mem j live).2
  exact ⟨coordinate M k _ L W (tr.primal i) cap,coordinate M k _ L W (tr.dual i) cap⟩

theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,h⟩ := RepairInputRegisters.both
  exact ⟨C,k,fun hn hm c => ⟨of_registers (h hn hm c).1,of_registers (h hn hm c).2⟩⟩

open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Table tableProduct)
open Multiflow.AlgorithmArithmeticCG (coordinates)
open RepairComparisonGridBits (gridVector)
open private CachedRepairProjection.readTable from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-- Everything charged outside the two digit searches consists of two
dense products, two coordinate differences and three final coordinate writes. -/
theorem reset_cost {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) :
    (RepairComparisonGrid.reset g T base trial).ops =
      (∑ i : Fin M, ((cell g (trial.x[i]-base.x[i])).2.length +
        (cell g (trial.s[i]-base.s[i])).2.length)) + 4*M*M + 5*M := by
  have len (x : ℚ) : (cell g x).2.length = (roundCell g x).ops := (cell_spec g x).2
  simp only [RepairComparisonGrid.reset,tableProduct,Vector.getElem_ofFn,Fin.getElem_fin,len]
  ring

/-- Every addition register is a sum over part of the row. This bound
therefore works with any enumeration of the finite sum in tableProduct. -/
def Dense {M : ℕ} (T : Table M) (v : Multiflow.AlgorithmArithmeticCG.Vec M) (W : ℕ) : Prop :=
  ∀ i : Fin M, (∀ j : Fin M, InputPolynomial.numdenWidth
    (CachedRepairProjection.readTable T i j * coordinates v j) ≤ W) ∧
    (∀ S : Finset (Fin M), InputPolynomial.numdenWidth
      (∑ j ∈ S, CachedRepairProjection.readTable T i j * coordinates v j) ≤ W) ∧
    InputPolynomial.numdenWidth (tableProduct T v).value[i] ≤ W

private theorem dense {M a b W : ℕ} {T : Table M} {v : Multiflow.AlgorithmArithmeticCG.Vec M}
    (tr : CachedRepairProjectionBits.DenseTrace T v a b) (term : a+b+1≤W)
    (sum : (a+b+1)*M+1≤W) : Dense T v W := by
  intro i
  exact ⟨fun j => (InputPolynomial.fits_length (tr.term i j)).trans term,
    fun S => (InputPolynomial.fits_length (tr.partialSum i S)).trans sum,
    (InputPolynomial.fits_length (tr.output i)).trans sum⟩

/-- The charge decomposition, both coordinate inputs, all rounded cells,
all dense-product registers and the three output writes for the same reset. -/
def FullReset {M : ℕ} (g : Grid) (T : Table M) (base trial out : Point M) (W : ℕ) : Prop :=
  (RepairComparisonGrid.reset g T base trial).ops =
    (∑ i : Fin M, ((cell g (trial.x[i]-base.x[i])).2.length +
      (cell g (trial.s[i]-base.s[i])).2.length)) + 4*M*M + 5*M ∧
  (∀ i : Fin M, Fits W (trial.x[i]-base.x[i]) ∧ Fits W (trial.s[i]-base.s[i]) ∧
    Coordinate g (trial.x[i]-base.x[i]) W ∧ Coordinate g (trial.s[i]-base.s[i]) W) ∧
  Dense T (gridVector g trial.x base.x) W ∧ Dense T (gridVector g trial.s base.s) W ∧
  RepairResetWrites.Writes g T base trial out W

def Resets (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let M := symDim (RepairTrial.count E d)
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let T := (CachedRepairProjection.prepare A).value
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let g := (setup M k).value
  ∀ q ∈ phases E Q (PhysicalRepairExecutionWork.run hn hm c).val.queries,
    let base := signAnchor E q
    let state := fun j => (runWith A T g base (rate M) j).value
    ∀ j<steps M ratio, FullReset g T base (nextPoint A (state j) (rate M)) (state (j+1)) W

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem resets_of_registers {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (known : RepairInputRegisters.Registers hn hm c W) : Resets hn hm c (3*W) := by
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let B := signAnchorBits m (2*Q.size)
  let H := phaseInputBits M (d+m) A.length 1 B k (steps M ratio)
  let Z := readoutBits M (d+m) A.length H
  let L := cellBits M k (Z+B+1)
  let P := CachedRepairProjectionBits.entryBits M (d+m) (2*A.length)
  have budget (b : ℕ) (mem : b ∈ widths M (d+m) A.length H k B) : b+1≤W := known.2.2 b mem
  have cellWidth := budget L (by simp [L,Z,widths])
  have termWidth := budget (P+L) (by simp [P,L,Z,widths])
  have sumWidth := budget ((P+L+1)*M) (by simp [P,L,Z,widths])
  dsimp only [Resets]
  intro q mem j live
  have tr := (known.2.1 q mem j live).2
  have cap : L≤3*W := by omega
  exact ⟨reset_cost _ _ _ _,
    fun i => ⟨(tr.primal i).input.widen cap,(tr.dual i).input.widen cap,
      coordinate M k _ L _ (tr.primal i) cap,coordinate M k _ L _ (tr.dual i) cap⟩,
    dense tr.primalRead (show P+L+1≤3*W by omega) (show (P+L+1)*M+1≤3*W by omega),
    dense tr.dualRead (show P+L+1≤3*W by omega) (show (P+L+1)*M+1≤3*W by omega),
    RepairResetWrites.of_registers known q mem j live⟩

theorem resets_both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Resets hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Resets hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,h⟩ := RepairInputRegisters.both
  refine ⟨3*C,k,?_⟩
  intro n m G hn hm c
  rw [Nat.mul_assoc]
  exact ⟨resets_of_registers (h hn hm c).1,resets_of_registers (h hn hm c).2⟩

open private Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private CachedRepairProjection.apply_value from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection

private theorem fits_of_width {q : ℚ} {W : ℕ} (h : InputPolynomial.numdenWidth q≤W) : Fits W q :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left ..).trans h) ((le_max_right ..).trans h)

/-- For one finite sum, add the terms from the end of the list back to the
front. Each term contributes its multiplication result and one accumulator
write, including the first addition to zero. -/
private def rowSum {M : ℕ} (term : Fin M → ℚ) : List (Fin M) → ℚ × List Event
  | [] => (0,[])
  | j::js =>
    let tail := rowSum term js
    let value := term j+tail.1
    (value,tail.2 ++ [.write (term j),.write value])

private theorem rowSum_value {M : ℕ} (f : Fin M → ℚ) (js : List (Fin M)) (nd : js.Nodup) :
    (rowSum f js).1 = ∑ j ∈ js.toFinset, f j := by
  induction js with
  | nil => simp [rowSum]
  | cons i js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp [rowSum,ih tail,fresh]

private theorem rowSum_length {M : ℕ} (f : Fin M → ℚ) (js : List (Fin M)) :
    (rowSum f js).2.length = 2*js.length := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [rowSum,List.length_append,List.length_cons,List.length_nil,ih]
    omega

private theorem rowSum_bounded {M W : ℕ} (f : Fin M → ℚ) (js : List (Fin M))
    (nd : js.Nodup) (term : ∀ j, Fits W (f j)) (part : ∀ S : Finset (Fin M), Fits W (∑ j∈S,f j)) :
    bounded W (rowSum f js).2 := by
  induction js with
  | nil => simp [rowSum]
  | cons j js ih =>
    have acc : Fits W (rowSum f (j::js)).1 := by
      rw [rowSum_value f _ nd]
      exact part _
    simp only [rowSum,bounded_append,bounded_cons,bounded_nil,and_true,Event.Bounded]
    exact ⟨ih (List.nodup_cons.mp nd).2,term j,acc⟩

/-- Production represents a matrix row as a Finset sum. Use the finite-index
list to order its independent additions in this external trace. -/
def dotRow {M : ℕ} (T : Table M) (v : Multiflow.AlgorithmArithmeticCG.Vec M) (i : Fin M) :=
  rowSum (fun j : Fin M => CachedRepairProjection.readTable T i j * coordinates v j) (List.finRange M)

theorem dotRow_value {M : ℕ} (T : Table M) (v : Multiflow.AlgorithmArithmeticCG.Vec M) (i : Fin M) :
    (dotRow T v i).1 = (tableProduct T v).value[i] := by
  unfold dotRow
  rw [rowSum_value _ _ (List.nodup_finRange M)]
  have full : (List.finRange M).toFinset = Finset.univ := by ext j; simp [List.mem_finRange]
  rw [full]
  exact (congrFun (CachedRepairProjection.apply_value T v) i).symm

private theorem dotRow_length {M : ℕ} (T : Table M) (v : Multiflow.AlgorithmArithmeticCG.Vec M) (i : Fin M) :
    (dotRow T v i).2.length=2*M := by
  simp only [dotRow,rowSum_length,List.length_finRange]

private theorem dotRow_bounded {M W : ℕ} {T : Table M} {v : Multiflow.AlgorithmArithmeticCG.Vec M}
    (h : Dense T v W) (i : Fin M) : bounded W (dotRow T v i).2 :=
  rowSum_bounded _ _ (List.nodup_finRange M) (fun j => fits_of_width ((h i).1 j))
    (fun s => fits_of_width ((h i).2.1 s))

private def blocks {M : ℕ} (f : Fin M → List Event) : List Event := (List.ofFn f).flatten

private theorem blocks_length {M : ℕ} (f : Fin M → List Event) :
    (blocks f).length = ∑ i, (f i).length := by
  simp only [blocks,List.length_flatten,List.map_ofFn,Fin.sum_ofFn,Function.comp_def]

private theorem blocks_bounded {M W : ℕ} {f : Fin M → List Event}
    (h : ∀ i, bounded W (f i)) : bounded W (blocks f) := by
  intro e mem
  obtain ⟨xs,hx,he⟩ := List.mem_flatten.mp mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i e he

private def displacement (g : Grid) (a b : ℚ) : List Event :=
  .write (a-b) :: (cell g (a-b)).2

private def finishWrites {M : ℕ} (T : Table M) (base : Point M)
    (x s : Multiflow.AlgorithmArithmeticCG.Vec M) (i : Fin M) : List Event :=
  let residual := x[i]-(dotRow T x i).1
  [.write residual,.write (base.x[i]+residual),.write (base.s[i]+(dotRow T s i).1)]

private def displacementVector {M : ℕ} (g : Grid) (a b : Multiflow.AlgorithmArithmeticCG.Vec M) :=
  Vector.ofFn fun i : Fin M => (cell g (a[i]-b[i])).1

private theorem displacementVector_eq {M : ℕ} (g : Grid) (a b : Multiflow.AlgorithmArithmeticCG.Vec M) :
    displacementVector g a b = gridVector g a b := by
  have val (q : ℚ) := (cell_spec g q).1
  apply Vector.ext
  intro j hj
  simp only [displacementVector,gridVector,Vector.getElem_ofFn,Fin.getElem_fin,val]

/-- The next state can be read solely from the instrumented digit searches
and the independently evaluated row sums. -/
def replayReset {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) : Point M :=
  let x := displacementVector g trial.x base.x
  let s := displacementVector g trial.s base.s
  ⟨Vector.ofFn (fun i : Fin M => base.x[i]+(x[i]-(dotRow T x i).1)),
   Vector.ofFn (fun i : Fin M => base.s[i]+(dotRow T s i).1),trial.μ⟩

theorem replayReset_value {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) :
    replayReset g T base trial = (RepairComparisonGrid.reset g T base trial).value := by
  simp only [replayReset,displacementVector_eq,dotRow_value]
  rfl

/-- All charged events of an affine reset. List order first materializes
the two vectors of rounded displacements, then their two matrix products,
then the three final field operations at each coordinate. Within a matrix
row we choose descending column indices. This is an order for evaluating
the finite sum in the cost model, independent of the compiler's reduction
order for Finset.sum. -/
def resetEvents {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) : List Event :=
  let x := displacementVector g trial.x base.x
  let s := displacementVector g trial.s base.s
  blocks (fun i : Fin M => displacement g trial.x[i] base.x[i]) ++
    blocks (fun i : Fin M => displacement g trial.s[i] base.s[i]) ++
    blocks (fun i : Fin M => (dotRow T x i).2) ++
    blocks (fun i : Fin M => (dotRow T s i).2) ++
    blocks (finishWrites T base x s)

theorem resetEvents_length {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) :
    (resetEvents g T base trial).length = (RepairComparisonGrid.reset g T base trial).ops := by
  rw [reset_cost]
  simp only [resetEvents,List.length_append,blocks_length,displacement,List.length_cons,
    List.length_nil,dotRow_length,finishWrites,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

/-- Every matrix accumulator in the list has the value of a finite partial
sum from the production bound. The three final writes read exactly the
matrix products whose event lists precede them. -/
theorem resetEvents_bounded {M W : ℕ} {g : Grid} {T : Table M} {base trial out : Point M}
    (h : FullReset g T base trial out W) : ∀ e ∈ resetEvents g T base trial, e.Bounded W := by
  obtain ⟨_,coords,px,ps,last⟩ := h
  have cellOk (a b : ℚ) (coord : Coordinate g (a-b) W) :
      bounded W (displacement g a b) := by
    obtain ⟨_,_,size,_,_,_,events⟩ := coord
    exact (bounded_cons ..).mpr ⟨size,events⟩
  change bounded W (resetEvents g T base trial)
  simp only [resetEvents,displacementVector_eq,bounded_append]
  repeat' apply And.intro
  · exact blocks_bounded (fun i => cellOk _ _ (coords i).2.2.1)
  · exact blocks_bounded (fun i => cellOk _ _ (coords i).2.2.2)
  · exact blocks_bounded (dotRow_bounded px)
  · exact blocks_bounded (dotRow_bounded ps)
  · apply blocks_bounded
    intro i
    obtain ⟨res,primal,dual,_,_⟩ := last i
    simp only [finishWrites,dotRow_value,bounded_cons,bounded_nil,and_true,Event.Bounded]
    exact ⟨fits_of_width res,fits_of_width primal,fits_of_width dual⟩

/-- Write the arithmetic result, or the rational argument of a digit test.
The typed event also retains the tested digit. -/
def Event.observed : Event → ℚ
  | .test _ x => x
  | .write x => x

def resetWrites {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) : List ℚ :=
  (resetEvents g T base trial).map Event.observed

theorem resetWrites_length {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) :
    (resetWrites g T base trial).length = (RepairComparisonGrid.reset g T base trial).ops := by
  simpa only [resetWrites,List.length_map] using resetEvents_length g T base trial

theorem resetWrites_width {M W : ℕ} {g : Grid} {T : Table M} {base trial out : Point M}
    (h : FullReset g T base trial out W) (q : ℚ) (mem : q ∈ resetWrites g T base trial) :
    InputPolynomial.numdenWidth q≤W+1 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have b := resetEvents_bounded h e he
  cases e with
  | test t x => exact InputPolynomial.fits_length b.2
  | write x => exact InputPolynomial.fits_length b

end Multiflow.DoubleClique.RepairExecutionWrites
