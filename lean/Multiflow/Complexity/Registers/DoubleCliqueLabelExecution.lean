import Multiflow.Complexity.Registers.DoubleCliqueDistanceExecution

/-! To locate a vertex in the continuous target, the label reader scans
each bank of terminals in order and keeps the nearer of the candidate and
the incumbent. Equal distances keep the incumbent. From each of the two
winning distances it subtracts from one and truncates at zero. -/
namespace Multiflow.DoubleClique.LabelExecution

open CoordinateDistances GeneratorRootBits RecursiveInputRegisters
open InputPolynomial (numdenWidth)
open private SparseWitness.leastFrom SparseWitness.nearest SparseWitness.point from
  Multiflow.Algorithm.PathRecovery.DoubleCliqueSparseWitness
open private DistanceExecution.feasible from Multiflow.Complexity.Registers.DoubleCliqueDistanceExecution

variable {n m : ℕ} {G : Network n m}

/-- Keep the ordered operands of every nearest-terminal comparison. -/
def scan (d : Fin k → ℚ) : List (Fin k) → Fin k → Fin k × List (ℚ × ℚ)
  | [], incumbent => (incumbent,[])
  | a :: rest, incumbent =>
    let comparison := (d a,d incumbent)
    let tail := scan d rest (if comparison.1 < comparison.2 then a else incumbent)
    (tail.1,comparison :: tail.2)

theorem scan_spec (d : Fin k → ℚ) (xs : List (Fin k)) (incumbent : Fin k) :
    (scan d xs incumbent).1 = SparseWitness.leastFrom d xs incumbent ∧
    (scan d xs incumbent).2.length = xs.length := by
  induction xs generalizing incumbent with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    let next := if d a < d incumbent then a else incumbent
    exact ⟨(ih next).1,congrArg Nat.succ (ih next).2⟩

private theorem scan_all (P : ℚ → Prop) (d : Fin k → ℚ) (bounded : ∀ i,P (d i))
    (xs : List (Fin k)) (incumbent : Fin k) :
    ∀ e ∈ (scan d xs incumbent).2, P e.1 ∧ P e.2 := by
  induction xs generalizing incumbent with
  | nil => simp [scan]
  | cons a xs ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨bounded a,bounded incumbent⟩
    · exact ih _ e tail

private abbrev chosen (pos : 0<k) (d : Fin k → ℚ) :=
  scan d (List.finRange k) ⟨0,pos⟩

private theorem chosen_name (pos : 0<k) (d : Fin k → ℚ) :
    (chosen pos d).1 = SparseWitness.nearest pos d :=
  (scan_spec ..).1

private theorem chosen_length (pos : 0<k) (d : Fin k → ℚ) : (chosen pos d).2.length = k :=
  (scan_spec ..).2.trans (List.length_finRange (n:=k))

private abbrev distanceAt (p : SparseWitness.Prices G) :=
  sparseTableDistance (sparseTable G p.coordinates)

private abbrev red (p : SparseWitness.Prices G) (hn : 0<n) (v : Fin G.nV) :=
  chosen hn (fun a => distanceAt p (.inl a) v)
private abbrev blue (p : SparseWitness.Prices G) (hm : 0<m) (v : Fin G.nV) :=
  chosen hm (fun b => distanceAt p (.inr b) v)

/-- Both selected names and both clamped coordinates are exactly those
written to the point table which is passed to the threshold search. -/
theorem point_written (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (v : Fin G.nV) :
    let point := (p.points hn hm)[v]
    let r := (red p hn v).1
    let b := (blue p hm v).1
    point.i = r ∧ point.j = b ∧ point.x = max 0 (1-distanceAt p (.inl r) v) ∧
      point.y = max 0 (1-distanceAt p (.inr b) v) := by
  simp [SparseWitness.Prices.points,Fin.getElem_fin,SparseWitness.point,red,blue,chosen_name,distanceAt]

inductive Operation where
  | compare (candidate incumbent : ℚ)
  | subtractFromOne (distance : ℚ)
  | clamp (difference : ℚ)

def Operation.Bounded (W : ℕ) : Operation → Prop
  | .compare a b => numdenWidth a ≤ W ∧ numdenWidth b ≤ W
  | .subtractFromOne d => numdenWidth 1 ≤ W ∧ numdenWidth d ≤ W ∧ numdenWidth (1-d) ≤ W
  | .clamp z => numdenWidth 0 ≤ W ∧ numdenWidth z ≤ W ∧ numdenWidth (max 0 z) ≤ W

private def comparisons (xs : List (ℚ × ℚ)) : List Operation :=
  xs.map fun e => .compare e.1 e.2

/-- One trace per stored vertex, including both bank scans and all four
operations on the two winning distances. -/
def events (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (v : Fin G.nV) : List Operation :=
  let r := red p hn v
  let b := blue p hm v
  let x := distanceAt p (.inl r.1) v
  let y := distanceAt p (.inr b.1) v
  comparisons r.2 ++ (comparisons b.2 ++
    [.subtractFromOne x,.clamp (1-x),.subtractFromOne y,.clamp (1-y)])

theorem events_length (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (v : Fin G.nV) :
    (events p hn hm v).length = n+m+4 := by
  simp only [events,comparisons,List.length_append,List.length_map,red,blue,chosen_length,
    List.length_cons,List.length_nil]
  omega

/-- This is the vertex-table term occurring in Prices.witnessOps. -/
theorem table_charge (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) :
    (∑ v : Fin G.nV, (events p hn hm v).length) = G.nV*(n+m+4) := by
  simp [events_length]

private theorem comparisons_all {xs : List (ℚ × ℚ)} {W : ℕ}
    (bounded : ∀ e ∈ xs, numdenWidth e.1 ≤ W ∧ numdenWidth e.2 ≤ W) :
    ∀ op ∈ comparisons xs, op.Bounded W := by
  intro op hit
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
  exact bounded e mem

theorem at_point {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (p : SparseWitness.Prices G) (regs : ScalarReadRegisters.WitnessRegisters p hn hm c W)
    (v : Fin G.nV) : ∀ op ∈ events p hn hm v, op.Bounded W := by
  have redOK := scan_all (P:=fun q => numdenWidth q ≤ W)
    (fun a : Fin n => distanceAt p (.inl a) v) (fun i => (regs.terminalTable (.inl i) v).1)
    (List.finRange n) ⟨0,hn⟩
  have blueOK := scan_all (P:=fun q => numdenWidth q ≤ W)
    (fun a : Fin m => distanceAt p (.inr a) v) (fun i => (regs.terminalTable (.inr i) v).1)
    (List.finRange m) ⟨0,hm⟩
  obtain ⟨x,rawX,outX⟩ := regs.terminalTable (.inl (red p hn v).1) v
  obtain ⟨y,rawY,outY⟩ := regs.terminalTable (.inr (blue p hm v).1) v
  have zero : numdenWidth 0 ≤ W := regs.distanceScan [] v v
  have one : numdenWidth 1 ≤ W := by
    have eqn : numdenWidth 1 = numdenWidth 0 := by
      change max (1 : ℕ).size (1 : ℕ).size = max (0 : ℕ).size (1 : ℕ).size
      simp
    rw [eqn]
    exact zero
  intro op mem
  rcases List.mem_append.mp mem with first | more
  · exact comparisons_all redOK op first
  rcases List.mem_append.mp more with second | heights
  · exact comparisons_all blueOK op second
  simp only [List.mem_cons,List.not_mem_nil,or_false] at heights
  rcases heights with rfl | rfl | rfl | rfl
  exacts [⟨one,x,rawX⟩,⟨zero,rawX,outX⟩,⟨one,y,rawY⟩,⟨zero,rawY,outY⟩]

def AtQuery (hn : 0<n) (hm : 0<m) (G : Network n m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  ∀ v op, op ∈ events (DistanceExecution.prices G b) hn hm v → op.Bounded W

private theorem of_registers {hn : 0<n} {hm : 0<m} {b : Fin G.nE → ℕ} {W : ℕ}
    (regs : ScalarReadRegisters.Registers hn hm b W) : AtQuery hn hm G b W := by
  obtain ⟨_,_,witness⟩ := regs
  exact fun v => at_point (DistanceExecution.prices G b)
    ((witness (DistanceExecution.feasible G b)).2.2.1) v

private theorem widen {a b : ℕ} (op : Operation) (h : op.Bounded a) (room : a ≤ b) :
    op.Bounded b := by
  cases op with
  | compare x y => exact ⟨h.1.trans room,h.2.trans room⟩
  | subtractFromOne x => exact ⟨h.1.trans room,h.2.1.trans room,h.2.2.trans room⟩
  | clamp x => exact ⟨h.1.trans room,h.2.1.trans room,h.2.2.trans room⟩

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    AtQuery hn hm G (ProjectionQueryBits.queryAt d a.rays) W := by
  obtain ⟨w,hw,reg⟩ := stages.label
  have all := of_registers (reg d mode a ha).1
  exact fun v op mem => widen op (all v op mem) hw

theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d) :
    ∃ ha hb, AtQuery ha hb H d W := by
  obtain ⟨w,hw,reg⟩ := stages.recursion
  obtain ⟨_,_,ha,hb,report⟩ := reg root initial history probe
  have all := of_registers report
  exact ⟨ha,hb,fun v op mem => widen op (all v op mem) hw⟩

end Multiflow.DoubleClique.LabelExecution
