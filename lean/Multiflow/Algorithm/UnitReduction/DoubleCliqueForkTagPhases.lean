import Multiflow.Complexity.Recursion.DoubleCliqueForkRunPotential
import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagResumeWork

/-! Alternating exhaustive fork scans and successful pure tags. The trace
specifies the selected tag, including the successful Boolean test. Each
fork phase is computed from its cached scalar and its physical worklist. -/
namespace Multiflow.DoubleClique.Island.ForkTagPhases
open PersistentForkLoop ForkValueScan PureTagResume ForkPhaseWork
open EdgePriceQuery OptimizedPricing PersistentCost AlgorithmArithmeticSparse
open private runWork runWork_spec LocalBound within_split from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private solver scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
variable {n m : ℕ} {hn : 0<n} {hm : 0<m}

structure State (hn : 0<n) (hm : 0<m) where
  graph : Network n m
  capacity : Fin graph.nE → ℕ
  scalar : Work ℕ
  pending : List (Fin graph.nV)
  unit : ∀ e, capacity e ≤ 1
  value_eq : prices hn hm graph capacity = scalar.value
  cache : Cached (prices hn hm) graph capacity pending
  work : Work (Output n m)
  work_eq : work = runWork (solver hn hm) scalar.value ((∑ e,capacity e)+1) graph capacity pending

abbrev State.base (s : State hn hm) := s.scalar.value

def initial (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) :
    State hn hm :=
  let first := solver hn hm G c
  let queue := List.finRange G.nV
  let phase := runWork (solver hn hm) first.value ((∑ e,c e)+1) G c queue
  ⟨G,c,first,queue,unit,rfl,fun v absent => (absent (List.mem_finRange v)).elim,phase,rfl⟩

abbrev State.out (s : State hn hm) := s.work.value

abbrev State.potential (s : State hn hm) := ForkTagPotential.size s.graph s.capacity

def rate (S : ℕ) := query S * ForkPhaseSchedule.multiplier S

private theorem size_fits {G : Network n m} {c : Fin G.nE → ℕ} {T : Network n m}
    {z : Fin T.nE → ℕ} (h : Within G.nV (G.nE+∑ j,c j) T z) :
    1+T.nV+T.nE ≤ ForkTagPotential.size G c := by
  have verts := h.vertices
  have edges := (Nat.le_add_right _ _).trans h.slots
  let live := ∑ j,c j
  change T.nE ≤ G.nE+live at edges
  change 1+T.nV+T.nE ≤ 1+G.nV+G.nE+2*live+8*ForkTagPotential.mass G c
  omega

private theorem work_spec (s : State hn hm) {S : ℕ} (room : s.potential ≤ S) :
    s.out = run (prices hn hm) s.base ((∑ e,s.capacity e)+1) s.graph s.capacity s.pending ∧
      s.work.ops ≤ s.out.calls * rate S := by
  let M := s.graph.nE + ∑ e,s.capacity e
  have within : Within s.graph.nV M s.graph s.capacity := ⟨le_rfl,le_rfl,s.unit⟩
  unfold State.out
  rw [s.work_eq]
  apply runWork_spec (solver hn hm) _ _ _ _ _ within
  intro T z h
  exact scalar_le hn hm T z h.unit ((size_fits (c:=s.capacity) h).trans room) le_rfl

private theorem run_unit (W : (G : Network n m) → (Fin G.nE → ℕ) → ℕ)
    (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV))
    (unit : ∀ e,c e≤1) :
    let out := run W base fuel G c vs
    ∀ e,out.capacity e≤1 := by
  induction fuel generalizing G with
  | zero => exact unit
  | succ fuel ih =>
    simp only [run]
    split
    · exact unit
    · next hit _ =>
      have h : Within G.nV (G.nE+∑ j,c j) G c := ⟨le_rfl,le_rfl,unit⟩
      exact ih _ _ _ (within_split h hit.split).unit

theorem State.closed (s : State hn hm) :
    ∀ v, ∀ Q : FourFork s.out.graph s.out.capacity v,
      queryScan (prices hn hm) (prices hn hm s.out.graph s.out.capacity) Q=none := by
  rw [(work_spec s le_rfl).1]
  exact run_no_split (prices hn hm) (fun _ => BoundedQuery.exact_value hn hm)
    _ _ _ _ _ s.value_eq s.cache (Nat.lt_succ_self _)

/-- The chosen tag is recorded on the actual output of the completed fork phase. -/
structure Tag (hn : 0<n) (hm : 0<m) (out : Output n m) where
  edge : Fin out.graph.nE
  one : out.capacity edge=1
  ordinary : IsOrdinaryEdge out.graph edge
  red : Bool → Fin n
  blue : Bool → Fin m
  f : Pinned out.graph
  priced : 0<lengthOf (G:=out.graph) f.val edge
  banks : TagRewards.BankShape red blue (f.val (out.graph.edge edge).1) (f.val (out.graph.edge edge).2)
  color : Bool
  passed : UnitEdgeDecision.test (G:=out.graph) (f.val (out.graph.edge edge).1)
    (f.val (out.graph.edge edge).2) (bill out.capacity f)
    (prices hn hm (tagNetwork edge red blue)) out.capacity edge color=true

def State.next (s : State hn hm) (a : Tag hn hm s.out) : State hn hm where
  graph := tagNetwork a.edge a.red a.blue
  capacity := cornerCapacity s.out.capacity a.edge a.color
  scalar := ⟨s.base+4,0⟩
  pending := queue s.out.graph a.edge []
  unit := by
    have u : ∀ e,s.out.capacity e≤1 := by
      rw [(work_spec s le_rfl).1]
      exact run_unit _ _ _ _ _ _ s.unit
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · by_cases hit : k=a.edge <;> simp [cornerCapacity,hit,u]
    · simp only [cornerCapacity,Fin.addCases_right]
      cases a.color <;> fin_cases k <;> decide
  value_eq := by
    obtain ⟨allowed,paid⟩ := Bool.and_eq_true_iff.mp a.passed
    have eq := PureTagForkCache.value_of_corner hn hm s.out.capacity a.edge a.one a.red a.blue a.f
      a.priced a.banks a.color ((UnitEdgeDecision.allowed_iff _ _ _).mp allowed)
      (of_decide_eq_true paid)
    have old : prices hn hm s.out.graph s.out.capacity = s.base := by
      rw [(work_spec s le_rfl).1]
      exact run_value _ _ _ _ _ _ s.value_eq
    exact eq.2.trans (congrArg (·+4) (eq.1.symm.trans old))
  cache := PureTagResume.cached hn hm s.out.capacity a.edge a.one a.red a.blue a.f a.priced
    a.banks a.color a.passed [] (fun v _ Q => s.closed v Q)
  work := let H := tagNetwork a.edge a.red a.blue
          let d := cornerCapacity s.out.capacity a.edge a.color
          runWork (solver hn hm) (s.base+4) ((∑ j,d j)+1) H d (queue s.out.graph a.edge [])
  work_eq := rfl

/-- Every constructor runs its queued fork queries to exhaustion. Following
a tag, the recursive call starts with precisely its two endpoints. -/
inductive Trace (hn : 0<n) (hm : 0<m) where
  | stop (s : State hn hm)
  | tag (s : State hn hm) (a : Tag hn hm s.out) (tail : Trace hn hm)

def Trace.first : Trace hn hm → State hn hm
  | .stop s => s
  | .tag s _ _ => s

/-- Physical transition checks are erased. All phase reports already reside
in the trace, so a later accounting pass reads its saved outputs. -/
def Trace.Valid : Trace hn hm → Prop
  | .stop _ => True
  | .tag s a tail => tail.first = s.next a ∧ tail.Valid

structure Report (n m : ℕ) where
  last : Output n m
  forks : ℕ
  tags : ℕ
  calls : ℕ
  ops : ℕ

def Trace.report : Trace hn hm → Report n m
  | .stop s => ⟨s.out,s.out.edits.length,0,s.out.calls,s.work.ops⟩
  | .tag s _ tail =>
    let rest := tail.report
    {rest with
      forks := s.out.edits.length+rest.forks
      tags := rest.tags+1
      calls := s.out.calls+rest.calls
      ops := s.work.ops+rest.ops}

private theorem phase_calls (s : State hn hm) :
    s.out.calls ≤ 3*s.pending.length+12*s.out.edits.length := by
  rw [(work_spec s le_rfl).1]
  exact (Nat.le_add_right _ _).trans (run_count _ _ _ _ _ _)

private theorem phase_drop (s : State hn hm) :
    ForkTagPotential.size s.out.graph s.out.capacity + 2*s.out.edits.length ≤ s.potential := by
  rw [(work_spec s le_rfl).1]
  exact ForkTagPotential.run_drop _ _ _ _ _ _

private theorem next_drop (s : State hn hm) (a : Tag hn hm s.out) :
    (s.next a).potential + 2 = ForkTagPotential.size s.out.graph s.out.capacity :=
  ForkTagPotential.tag_drop a.edge a.one a.ordinary a.red a.blue a.color

/-- Every counted split and every successful tag decreases the physical
potential by at least two. -/
theorem Trace.edit_bound (p : Trace hn hm) (ok : p.Valid) :
    ForkTagPotential.size p.report.last.graph p.report.last.capacity +
      2*(p.report.forks+p.report.tags) ≤ p.first.potential := by
  induction p with
  | stop s => simpa only [report,first,Nat.add_zero] using phase_drop s
  | tag s a tail ih =>
    have drop := phase_drop s
    have tag := next_drop s a
    have rec := ih ok.2
    rw [ok.1] at rec
    simp only [report,first]
    omega

/-- Count precisely the calls reported by the real fork scans, including
unsuccessful pairings and the final unsuccessful scan in each phase. -/
theorem Trace.calls_bound (p : Trace hn hm) (ok : p.Valid) :
    p.report.calls ≤ 3*p.first.pending.length+12*p.report.forks+6*p.report.tags := by
  induction p with
  | stop s => simpa only [report,first,Nat.mul_zero,Nat.add_zero] using phase_calls s
  | tag s a tail ih =>
    have count := phase_calls s
    have two : (s.next a).pending.length = 2 := rfl
    have rec := ih ok.2
    rw [ok.1,two] at rec
    simp only [report,first]
    omega

/-- Actual scalar arithmetic for all fork queries in the trace. -/
theorem Trace.ops_bound (p : Trace hn hm) (ok : p.Valid) {S : ℕ}
    (room : p.first.potential ≤ S) : p.report.ops ≤ p.report.calls * rate S := by
  induction p with
  | stop s => exact (work_spec s room).2
  | tag s a tail ih =>
    have drop := phase_drop s
    have tag := next_drop s a
    have smaller : (s.next a).potential ≤ s.potential := by omega
    have rec := ih ok.2 (ok.1.symm ▸ smaller.trans room)
    exact (Nat.add_le_add (work_spec s room).2 rec).trans_eq (Nat.add_mul ..).symm

theorem Trace.closed (p : Trace hn hm) :
    ∀ v, ∀ Q : FourFork p.report.last.graph p.report.last.capacity v,
      queryScan (prices hn hm) (prices hn hm p.report.last.graph p.report.last.capacity) Q=none := by
  induction p with
  | stop s => exact s.closed
  | tag _ _ _ ih => exact ih

/-- A caller can select any successful ordinary tag on the returned fork
phase, or stop. The resulting run stores each measured phase once. -/
abbrev Select (hn : 0<n) (hm : 0<m) := (s : State hn hm) → Option (Tag hn hm s.out)

def drive (select : Select hn hm) : ℕ → State hn hm → Trace hn hm
  | 0,s => .stop s
  | k+1,s =>
    match select s with
    | none => .stop s
    | some a => .tag s a (drive select k (s.next a))

private theorem drive_valid (select : Select hn hm) (k : ℕ) (s : State hn hm) :
    (drive select k s).first = s ∧ (drive select k s).Valid := by
  induction k generalizing s with
  | zero => exact ⟨rfl,True.intro⟩
  | succ k ih =>
    simp only [drive]
    split
    · exact ⟨rfl,True.intro⟩
    · next a _ => exact ⟨rfl, ih (s.next a)⟩

def Trace.lastPhase : Trace hn hm → State hn hm
  | .stop s => s
  | .tag _ _ tail => tail.lastPhase

private theorem drive_stop (select : Select hn hm) (k : ℕ) (s : State hn hm)
    (enough : s.potential ≤ k) : select (drive select k s).lastPhase=none := by
  induction k generalizing s with
  | zero =>
    change 1+s.graph.nV+s.graph.nE+2*(∑ e,s.capacity e)+8*ForkTagPotential.mass s.graph s.capacity ≤ 0 at enough
    omega
  | succ k ih =>
    simp only [drive]
    split
    · next h => exact h
    · next a _ =>
      have drop := phase_drop s
      have tag := next_drop s a
      exact ih (s.next a) (by omega)

def execute (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀ e,c e≤1)
    (select : Select hn hm) : Trace hn hm :=
  drive select (1+G.nV+11*G.nE) (initial hn hm G c unit)

/-- Charge the scalar used to initialize the very first phase exactly once.
The initial query, the executed pairings and their returned operation
counts depend only on the input and the sequence of selected tags. -/
def initializedReport (p : Trace hn hm) : Report n m :=
  let r := p.report
  {r with calls := 1+r.calls, ops := p.first.scalar.ops+r.ops}

theorem initialized_counts (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (p : Trace hn hm) (ok : p.Valid) (started : p.first=initial hn hm G c unit) :
    let r := initializedReport p
    ForkTagPotential.size r.last.graph r.last.capacity+2*(r.forks+r.tags) ≤ ForkTagPotential.size G c ∧
      r.calls ≤ 1+3*G.nV+12*r.forks+6*r.tags := by
  have edits := p.edit_bound ok
  have count := p.calls_bound ok
  rw [started] at edits count
  refine ⟨edits,?_⟩
  change p.report.calls ≤ 3*(List.finRange G.nV).length+12*p.report.forks+6*p.report.tags at count
  rw [List.length_finRange] at count
  change 1+p.report.calls ≤ 1+3*G.nV+12*p.report.forks+6*p.report.tags
  omega

/-- A unit input with S = 1+V+11E has at most 9S scalar evaluations and
at most 11,520,000,000 S³ (√S+1) (1+clog₂ S)⁴ fork-scan arithmetic operations,
including the initial scalar. Selecting and testing the next tag is a
separate operation. -/
theorem initialized_physical (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (p : Trace hn hm) (ok : p.Valid) (started : p.first=initial hn hm G c unit) :
    let S := 1+G.nV+11*G.nE
    let r := initializedReport p
    r.calls ≤ 9*S ∧ r.ops ≤ 11520000000*S^3*(S.sqrt+1)*(1+Nat.clog 2 S)^4 := by
  let S := 1+G.nV+11*G.nE
  let r := initializedReport p
  have room := ForkTagPotential.unit_bound G c unit
  obtain ⟨edits,calls⟩ := initialized_counts hn hm G c unit p ok started
  have bound : r.calls ≤ 9*S := by
    change ForkTagPotential.size r.last.graph r.last.capacity + 2*(r.forks+r.tags) ≤
      ForkTagPotential.size G c at edits
    change r.calls ≤ 1+3*G.nV+12*r.forks+6*r.tags at calls
    dsimp only [S]
    omega
  refine ⟨bound,?_⟩
  have probe := p.ops_bound ok (S:=S) (by rw [started]; exact room)
  have first : p.first.scalar.ops ≤ rate S := by
    rw [started]
    exact scalar_le hn hm G c unit (s:=S) (by dsimp only [S]; omega) le_rfl
  have total : r.ops ≤ r.calls * rate S :=
    (Nat.add_le_add first probe).trans_eq (by change rate S + _ = (1+p.report.calls)*rate S; ring)
  apply (total.trans (Nat.mul_le_mul_right _ bound)).trans_eq
  unfold rate query ForkPhaseSchedule.multiplier
  ring

/-- The graph supplies enough fuel to reach the caller's stopping decision.
The scalar bound covers the complete returned trace of fork scans. -/
theorem execute_spec (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (select : Select hn hm) :
    let p := execute hn hm G c unit select
    let r := initializedReport p
    let S := 1+G.nV+11*G.nE
    select p.lastPhase=none ∧
      (∀ v, ∀ Q : FourFork r.last.graph r.last.capacity v,
        queryScan (prices hn hm) (prices hn hm r.last.graph r.last.capacity) Q=none) ∧
      ForkTagPotential.size r.last.graph r.last.capacity+2*(r.forks+r.tags) ≤ ForkTagPotential.size G c ∧
      r.calls ≤ 1+3*G.nV+12*r.forks+6*r.tags ∧ r.calls ≤ 9*S ∧
      r.ops ≤ 11520000000*S^3*(S.sqrt+1)*(1+Nat.clog 2 S)^4 := by
  let s := initial hn hm G c unit
  let S := 1+G.nV+11*G.nE
  let p := drive select S s
  obtain ⟨first,ok⟩ := drive_valid select S s
  obtain ⟨edits,calls⟩ := initialized_counts hn hm G c unit p ok first
  exact ⟨drive_stop select S s (ForkTagPotential.unit_bound G c unit),p.closed,edits,calls,
    initialized_physical hn hm G c unit p ok first⟩

end Multiflow.DoubleClique.Island.ForkTagPhases
