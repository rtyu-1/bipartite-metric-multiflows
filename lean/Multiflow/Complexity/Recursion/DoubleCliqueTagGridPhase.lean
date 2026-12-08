import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCountRecovery
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedGridSearch

/-! One physical recursion interleaves the fork worklist and the positive-edge
sweep. A fork's children keep the four exposed neighbors and a pure tag
restarts at its two endpoints with doubled value increased by four. The
leaf is reached only after both scans have failed. -/
namespace Multiflow.DoubleClique.Island.TagGridPhase
open GeneratorAssembly ForkGridPhase ForkTagPhases PersistentForkLoop ForkPhaseWork
open EdgePriceQuery ForkValueScan OptimizedPricing
open private F attained found child_unit base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scanWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
variable {n m k : ℕ}

abbrev Leaf (hn : 2≤n) (hm : 2≤m) (k : ℕ) := (o : Output n m) →
  (∀ e,o.capacity e≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J, Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v, ∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  (PositiveTagSelector.sweep hn hm o).value=none → ForkGridPhase.Answer o.graph o.capacity k

/-- Solve the terminal state with its cached value. The global sharp-grid
existence theorem is used only to prove termination of the bounded search. -/
def boundedLeaf (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (universal : EulerBound n m k) : Leaf hn hm k :=
  fun o _ eu base value _ _ => BoundedGridSearch.solveAtValue hk o.capacity base value
    (universal o.graph o.capacity eu)

/-- A physical path reader for a passed tag. The parent/child types retain
original edge IDs. A fork always uses the concrete `ForkCountRead` reader. -/
abbrev TagReader (hn : 0<n) (hm : 0<m) (k : ℕ) := {o : Output n m} →
  (a : Tag hn hm o) → ForkGridPhase.Answer (tagNetwork a.edge a.red a.blue)
    (cornerCapacity o.capacity a.edge a.color) k → ForkGridPhase.Answer o.graph o.capacity k

structure Report (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) where
  answer : ForkGridPhase.Answer G c k
  positive : ∀ z ∈ answer.val, 0 < z.2
  forks : ℕ
  tags : ℕ
  forkCalls : ℕ
  forkOps : ℕ
  selectorOps : ℕ
  forkReadOps : ℕ
  tagReadOps : ℕ

private def report {G : Network n m} {c : Fin G.nE → ℕ} (answer : ForkGridPhase.Answer G c k)
    (forks tags calls forkOps selectorOps readOps tagReadOps : ℕ) : Report G c k where
  answer := ⟨RawPaths.positiveCounts answer.val,RawPaths.positiveCounts_optimal answer.property⟩
  positive := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  forks := forks
  tags := tags
  forkCalls := calls
  forkOps := forkOps
  selectorOps := selectorOps
  forkReadOps := readOps
  tagReadOps := tagReadOps

private def output (G : Network n m) (c : Fin G.nE → ℕ) (calls : ℕ) : Output n m :=
  ⟨G,c,[],[],calls⟩

private theorem tag_unit {o : Output n m} {hn : 0<n} {hm : 0<m} (a : Tag hn hm o)
    (u : ∀ e,o.capacity e≤1) : ∀ i,cornerCapacity o.capacity a.edge a.color i ≤ 1 := by
  intro j
  refine Fin.addCases (fun e => ?_) (fun i => ?_) j
  · by_cases hit : e=a.edge <;> simp [cornerCapacity,hit,u]
  · simp only [cornerCapacity,Fin.addCases_right]
    cases a.color <;> fin_cases i <;> decide

private theorem tag_euler {o : Output n m} {hn : 0<n} {hm : 0<m} (a : Tag hn hm o)
    (eu : InnerEuler o.graph o.capacity) :
    InnerEuler (tagNetwork a.edge a.red a.blue) (cornerCapacity o.capacity a.edge a.color) := by
  intro v hv
  rw [corner_degree o.capacity a.edge a.one a.red a.blue a.color v hv]
  exact eu v hv

private theorem tag_base (hn : 0<n) (hm : 0<m) {o : Output n m} {base : ℕ}
    (parent : values (F hn hm) o.graph o.capacity=base) (a : Tag hn hm o) :
    values (F hn hm) (tagNetwork a.edge a.red a.blue) (cornerCapacity o.capacity a.edge a.color)=base+4 := by
  obtain ⟨allowed,paid⟩ := Bool.and_eq_true_iff.mp a.passed
  have eq := PureTagForkCache.value_of_corner hn hm o.capacity a.edge a.one a.red a.blue a.f
    a.priced a.banks a.color ((UnitEdgeDecision.allowed_iff _ _ _).mp allowed) (of_decide_eq_true paid)
  exact eq.2.trans (congrArg (·+4) (eq.1.symm.trans parent))

private def tagRead {o : Output n m} {hn : 0<n} {hm : 0<m} (a : Tag hn hm o)
    (rows : Counts (tagNetwork a.edge a.red a.blue)) : ℕ :=
  CornerReadWork.measureCounts rows ((leftActive a.color).natAdd o.graph.nE)
    ((rightActive a.color).natAdd o.graph.nE)

private def drive (hn : 2≤n) (hm : 2≤m)
    (read : TagReader (by omega : 0<n) (by omega : 0<m) k) (leaf : Leaf hn hm k) :
    (fuel : ℕ) → (G : Network n m) → (c : Fin G.nE → ℕ) → (vs : List (Fin G.nV)) →
    (∀ e,c e≤1) → InnerEuler G c → (base : ℕ) →
    values (F (by omega : 0<n) (by omega : 0<m)) G c=base →
    Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs →
    ForkTagPotential.size G c ≤ fuel → Report G c k
  | 0,G,c,_,_,_,_,_,_,room => False.elim (by
      unfold ForkTagPotential.size ForkPhaseSchedule.size at room
      omega)
  | f+1,G,c,vs,unit,eu,base,parent,cache,room =>
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let q := scanWork (F pn pm) base G c vs
    match hit : q.value.hit with
    | some h =>
      let p := h.split
      let child := found pn pm base vs unit h hit
      let next := drive hn hm read leaf f (queryGraph p) (queryCapacity p)
        (nextPending (G:=G) h q.value.pending) (child_unit p unit) (ForkCountRead.innerEuler p eu)
        base child (cache_of_hit pn pm vs unit parent cache h hit)
        (by have drop := ForkTagPotential.split_drop p; omega)
      let answer := ForkCountRead.recover p (values (F pn pm))
        (fun H => BoundedQuery.exact_value (G:=H) pn pm) (fun H => pinned_minmax H pn pm)
        (child.trans parent.symm) next.answer.val next.answer.property
      let physical := ForkCountRead.readWithWork p next.answer.val
      ⟨⟨physical.1,answer.property⟩,ForkCountRead.read_positive p _ next.positive,
        next.forks+1,next.tags,q.value.calls+next.forkCalls,q.ops+next.forkOps,
        next.selectorOps,next.forkReadOps+physical.2,next.tagReadOps⟩
    | none =>
      let o := output G c q.value.calls
      let closed := closed_of_miss pn pm vs unit parent cache hit
      let tag := PositiveTagSelector.sweep hn hm o
      match mark : tag.value with
      | none => report (leaf o unit eu base (attained pn pm parent) closed mark)
          0 0 q.value.calls q.ops tag.ops 0 0
      | some a =>
        let old : Cached (PureTagResume.prices pn pm) o.graph o.capacity [] :=
          fun v _ Q => by rw [show PureTagResume.prices pn pm o.graph o.capacity=base from parent]; exact closed v Q
        let next := drive hn hm read leaf f (tagNetwork a.edge a.red a.blue)
          (cornerCapacity o.capacity a.edge a.color) (PureTagResume.queue o.graph a.edge [])
          (tag_unit a unit) (tag_euler a eu) (base+4) (tag_base pn pm parent a)
          (PureTagResume.cached pn pm o.capacity a.edge a.one a.red a.blue a.f a.priced a.banks
            a.color a.passed [] old)
          (by have drop := ForkTagPotential.tag_drop (c:=o.capacity) a.edge a.one a.ordinary a.red a.blue a.color
              change ForkTagPotential.size o.graph o.capacity ≤ f+1 at room; omega)
        report (read a next.answer) next.forks (next.tags+1) (q.value.calls+next.forkCalls)
          (q.ops+next.forkOps) (tag.ops+next.selectorOps) next.forkReadOps
          (next.tagReadOps+tagRead a next.answer.val)

/-- Start from the cached doubled optimum with a full physical queue. -/
def withReaderAtValue (hn : 2≤n) (hm : 2≤m)
    (read : TagReader (by omega : 0<n) (by omega : 0<m) k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J, Optimal G c J → (base:ℝ)=2*value J) : Report G c k :=
  drive hn hm read leaf (1+G.nV+11*G.nE) G c (List.finRange G.nV) unit eu base
    (base_eq (by omega) (by omega) cost) (fun v absent => (absent (List.mem_finRange v)).elim)
    (ForkTagPotential.unit_bound G c unit)

/-- The continuation receives a physical terminal state with no successful fork
or tag. Both kinds of edits are lifted constructively to original path rows. -/
def solveAtValue (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J, Optimal G c J → (base:ℝ)=2*value J) : Report G c k :=
  withReaderAtValue hn hm (CornerCountRead.recover (by omega) (by omega) hk) leaf
    G c unit eu base cost

/-- Read the initial scalar once and propagate its value along every edit. -/
def solve (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c) : Report G c k :=
  let first := F (by omega : 0<n) (by omega : 0<m) G c
  let r := solveAtValue hn hm hk leaf G c unit eu first.value (attained (by omega) (by omega) rfl)
  {r with forkCalls := 1+r.forkCalls, forkOps := first.ops+r.forkOps}

end Multiflow.DoubleClique.Island.TagGridPhase
