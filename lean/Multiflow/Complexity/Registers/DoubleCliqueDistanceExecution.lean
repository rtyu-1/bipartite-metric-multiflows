import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! The label reader builds its distance to a terminal by taking a maximum of
absolute coordinate differences. The actual loop charges for a negation only
when the difference is negative. The following execution records both
operands of every comparison and each fraction formed by that loop. -/
namespace Multiflow.DoubleClique.DistanceExecution

open OptimizedPricing SparseNewton Barrier SparseValue RecursiveRoundedPriceBits
open CoordinateDistances GeneratorRootBits RecursiveInputRegisters
open InputPolynomial (numdenWidth)
open private CoordinateDistances.entry_sparseTable from Multiflow.Model.TerminalMetrics.DoubleCliqueCoordinateDistances
open private SparseValue.decode from Multiflow.Optimization.Pricing.DoubleCliqueSparseValue
open private BoundedQuery.objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

variable {n m : ℕ} {G : Network n m}

/-- A decoded pin is loaded by casting its integer label. In the distance
loop the maximum returns one operand, and the sign test compares against zero. -/
inductive Instruction where
  | loadPin (value : ℤ)
  | subtract (left right : ℚ)
  | testSign (difference : ℚ)
  | negate (difference : ℚ)
  | maximum (left right : ℚ)

def Instruction.Bounded (W : ℕ) : Instruction → Prop
  | .loadPin a => numdenWidth (a : ℚ) ≤ W
  | .subtract a b => numdenWidth a ≤ W ∧ numdenWidth b ≤ W ∧ numdenWidth (a-b) ≤ W
  | .testSign z => numdenWidth z ≤ W ∧ numdenWidth 0 ≤ W
  | .negate z => numdenWidth z ≤ W ∧ numdenWidth (-z) ≤ W
  | .maximum a b => numdenWidth a ≤ W ∧ numdenWidth b ≤ W ∧ numdenWidth (max a b) ≤ W

def run {ι V : Type*} (p : ι → V → ℚ) (u v : V) : List ι → ℚ × List Instruction
  | [] => (0,[])
  | i :: is =>
    let tail := run p u v is
    let a := p i u
    let b := p i v
    let z := a-b
    if z < 0 then
      (max (-z) tail.1, tail.2 ++ [.subtract a b,.testSign z,.negate z,.maximum (-z) tail.1])
    else
      (max z tail.1, tail.2 ++ [.subtract a b,.testSign z,.maximum z tail.1])

theorem run_spec {ι V : Type*} (p : ι → V → ℚ) (u v : V) (is : List ι) :
    (run p u v is).1 = (distanceWithWork is p u v).1 ∧
    (run p u v is).2.length = (distanceWithWork is p u v).2 := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    by_cases neg : p i u-p i v < 0
    · simp only [run,distanceWithWork,List.foldr_cons,if_pos neg,List.length_append,
        List.length_cons,List.length_nil]
      exact ⟨congrArg (max (-(p i u-p i v))) ih.1,congrArg (fun k : ℕ => k+4) ih.2⟩
    · simp only [run,distanceWithWork,List.foldr_cons,if_neg neg,List.length_append,
        List.length_cons,List.length_nil]
      exact ⟨congrArg (max (p i u-p i v)) ih.1,congrArg (fun k : ℕ => k+3) ih.2⟩

private theorem max_bits {a b : ℚ} {W : ℕ} (left : numdenWidth a ≤ W) (right : numdenWidth b ≤ W) :
    numdenWidth (max a b) ≤ W := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using right
  · simpa only [max_eq_left h] using left

private theorem run_bounded {hn : 0<n} {hm : 0<m} {b : Fin G.nE → ℕ} {W : ℕ}
    (p : SparseWitness.Prices G) (regs : ScalarReadRegisters.WitnessRegisters p hn hm b W)
    (u v : Fin G.nV) (is : List (Coordinate n m)) :
    ∀ op ∈ (run p.coordinates u v is).2, op.Bounded W := by
  induction is with
  | nil => simp [run]
  | cons i is ih =>
    have left := regs.coordinates i u
    have right := regs.coordinates i v
    obtain ⟨diff,opposite,_⟩ := regs.axes i u v
    have zero : numdenWidth 0 ≤ W := regs.distanceScan [] u v
    have tail : numdenWidth (run p.coordinates u v is).1 ≤ W := by
      rw [(run_spec p.coordinates u v is).1]
      exact regs.distanceScan is u v
    intro op mem
    by_cases neg : p.coordinates i u-p.coordinates i v < 0
    · rw [run,if_pos neg] at mem
      rcases List.mem_append.mp mem with earlier | last
      · exact ih op earlier
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
        rcases last with rfl | rfl | rfl | rfl
        exacts [⟨left,right,diff⟩,⟨diff,zero⟩,⟨diff,opposite⟩,⟨opposite,tail,max_bits opposite tail⟩]
    · rw [run,if_neg neg] at mem
      rcases List.mem_append.mp mem with earlier | last
      · exact ih op earlier
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
        rcases last with rfl | rfl | rfl
        exacts [⟨left,right,diff⟩,⟨diff,zero⟩,⟨diff,tail,max_bits diff tail⟩]

private abbrev finalPoint (G : Network n m) (b : Fin G.nE → ℕ) :=
  (RoundedWork.pricePoint G (cp G b) (ratio b)).value

private theorem feasible (G : Network n m) (b : Fin G.nE → ℕ) :
    ∀ r ∈ rows G, 0 ≤ Multiflow.AlgorithmArithmeticSparse.slack r (finalPoint G b) := by
  have budget := BoundedQuery.objective_budget b _ (BoundedQuery.le_upper b)
  unfold finalPoint
  rw [RoundedWork.pricePoint_value _ _ _ budget]
  exact fun r hr => ((RoundedPriceCertificate.last_state G _ _ budget).2.1 r hr).le

/-- The table uses the coordinates decoded from the particular query's
computed endpoint. Its construction is independent of the proof of feasibility. -/
def prices (G : Network n m) (b : Fin G.nE → ℕ) : SparseWitness.Prices G :=
  readPrices (finalPoint G b) (feasible G b)

theorem returned_labels (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (RoundedScalar.report hn hm b).value.1 = (prices G b).witness hn hm b ∧
    (RoundedGridReply.reply hn hm b).label = (prices G b).witness hn hm b := by
  exact ⟨rfl,(OriginalScalarRead.reply_is_report hn hm b).trans rfl⟩

/-- The terminal branch loads its integer pin. The unpinned branch performs
one rational subtraction and stores the result in the coordinate table. -/
def coordinateWrites (G : Network n m) (b : Fin G.nE → ℕ) (i : Coordinate n m)
    (v : Fin G.nV) : List Instruction :=
  match (Prepared.owners G)[v.val] with
  | some t => [.loadPin (terminalValue i t)]
  | none => [.subtract (finalPoint G b)[(index G (.inr (i,v))).val] 4]

theorem coordinate_value (G : Network n m) (b : Fin G.nE → ℕ) (i : Coordinate n m) (v : Fin G.nV) :
    (prices G b).coordinates i v =
      match (Prepared.owners G)[v.val] with
      | some t => (terminalValue i t : ℚ)
      | none => (finalPoint G b)[(index G (.inr (i,v))).val] - 4 := by
  simp only [prices,readPrices,Fin.getElem_fin,Vector.getElem_ofFn,Equiv.symm_apply_apply,Fin.eta,
    SparseValue.decode]
  cases (Prepared.owners G)[v.val] <;> rfl

def DecodeBound (G : Network n m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  ∀ i v op, op ∈ coordinateWrites G b i v → op.Bounded W

def cell (G : Network n m) (b : Fin G.nE → ℕ) (t : Terminal n m) (v : Fin G.nV) :=
  run (prices G b).coordinates (G.terminal t) v (axes n m)

/-- Each trace yields the stored distance and exactly the charge attached to
that terminal/vertex occurrence in the production table. -/
theorem cell_spec (G : Network n m) (b : Fin G.nE → ℕ) (t : Terminal n m) (v : Fin G.nV) :
    let stored := (sparseTable G (prices G b).coordinates).entry t v
    (cell G b t v).1 = stored.1 ∧ (cell G b t v).2.length = stored.2 := by
  dsimp only
  rw [CoordinateDistances.entry_sparseTable]
  exact run_spec _ _ _ _

theorem table_charge (G : Network n m) (b : Fin G.nE → ℕ) :
    (∑ t : Terminal n m, ∑ v : Fin G.nV, (cell G b t v).2.length) =
    ∑ t : Terminal n m, ∑ v : Fin G.nV, ((sparseTable G (prices G b).coordinates).entry t v).2 := by
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl fun v _ => (cell_spec G b t v).2

def TableBound (G : Network n m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  ∀ t v op, op ∈ (cell G b t v).2 → op.Bounded W

private theorem of_registers {hn : 0<n} {hm : 0<m} {b : Fin G.nE → ℕ} {W : ℕ}
    (regs : ScalarReadRegisters.Registers hn hm b W) : TableBound G b W := by
  obtain ⟨_,_,witness⟩ := regs
  have records := (witness (feasible G b)).2.2.1
  exact fun t v => run_bounded (prices G b) records (G.terminal t) v (axes n m)

private theorem decode_of_registers {hn : 0<n} {hm : 0<m} {b : Fin G.nE → ℕ} {W : ℕ}
    (regs : ScalarReadRegisters.Registers hn hm b W) : DecodeBound G b (max W 3) := by
  obtain ⟨point,_,witness⟩ := regs
  have records := (witness (feasible G b)).2.2.1
  intro i v op hit
  cases owner : (Prepared.owners G)[v.val] with
  | some t =>
    simp only [coordinateWrites,owner,List.mem_singleton] at hit
    subst op
    have output : numdenWidth ((prices G b).coordinates i v) ≤ W := records.coordinates i v
    rw [coordinate_value,owner] at output
    exact output.trans (le_max_left _ _)
  | none =>
    simp only [coordinateWrites,owner,List.mem_singleton] at hit
    subst op
    have input := point (index G (.inr (i,v)))
    have output : numdenWidth ((prices G b).coordinates i v) ≤ W := records.coordinates i v
    rw [coordinate_value,owner] at output
    have four : numdenWidth (4 : ℚ) ≤ 3 := by
      change max (4 : ℕ).size (1 : ℕ).size ≤ 3
      exact max_le (Nat.size_le.mpr (by decide)) (Nat.size_le.mpr (by decide))
    exact ⟨input.trans (le_max_left _ _),four.trans (le_max_right _ _),output.trans (le_max_left _ _)⟩

theorem Instruction.Bounded.mono {W U : ℕ} {op : Instruction} (ok : op.Bounded W) (h : W ≤ U) :
    op.Bounded U := by
  cases op with
  | loadPin a => exact le_trans ok h
  | subtract a b => exact ⟨ok.1.trans h,ok.2.1.trans h,ok.2.2.trans h⟩
  | testSign z => exact ⟨ok.1.trans h,ok.2.trans h⟩
  | negate z => exact ⟨ok.1.trans h,ok.2.trans h⟩
  | maximum a b => exact ⟨ok.1.trans h,ok.2.1.trans h,ok.2.2.trans h⟩

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    DecodeBound G (ProjectionQueryBits.queryAt d a.rays) (max W 3) ∧
    TableBound G (ProjectionQueryBits.queryAt d a.rays) W := by
  obtain ⟨w,hw,reg⟩ := stages.label
  have report := (reg d mode a ha).1
  have all := of_registers report
  have decoder := decode_of_registers report
  exact ⟨fun i v op hit => (decoder i v op hit).mono (max_le_max hw le_rfl),
    fun t v op hit => (all t v op hit).mono hw⟩

theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d) :
    DecodeBound H d (max W 3) ∧ TableBound H d W := by
  obtain ⟨w,hw,reg⟩ := stages.recursion
  obtain ⟨_,_,ha,hb,report⟩ := reg root initial history probe
  have all := of_registers (hn:=ha) (hm:=hb) report
  have decoder := decode_of_registers report
  exact ⟨fun i v op hit => (decoder i v op hit).mono (max_le_max hw le_rfl),
    fun t v op hit => (all t v op hit).mono hw⟩

end Multiflow.DoubleClique.DistanceExecution
