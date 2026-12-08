import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchGrid
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex

/-! The persistent color archive certifies the compact terminal state without
replaying any of its old edge or fork queries. A successful corner is
incompatible with the stored grid-half invariant. -/
namespace Multiflow.DoubleClique.Island.LiveCore
open ForkValueScan EdgePriceQuery PersistentForkLoop PureTagResume OptimizedPricing
open FrozenColorCache FrozenBatchPhase FrozenBatchSelector ForkGridPhase GeneratorAssembly
open private endpoint₁ endpoint₂ from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m k : ℕ}

private theorem no_tag (hn : 0<n) (hm : 0<m) (o : Output n m)
    (archive : ∀ j,IsOrdinaryEdge o.graph j → 0<o.capacity j → 0<cutLength o.capacity j → Frozen o.capacity j)
    (a : ForkTagPhases.Tag hn hm o) : False := by
  obtain ⟨allow,paid⟩ := Bool.and_eq_true_iff.mp a.passed
  have cost := (PureTagForkCache.value_of_corner hn hm o.capacity a.edge a.one a.red a.blue a.f a.priced
    a.banks a.color ((UnitEdgeDecision.allowed_iff _ _ _).mp allow) (of_decide_eq_true paid)).1
  obtain ⟨b,mb,eq⟩ := BoundedQuery.exact_value (G:=o.graph) hn hm o.capacity
  have minPin : a.f∈minimizers o.graph o.capacity := (minimum_iff _ _).mpr (fun p =>
    (cost.symm.trans eq).le.trans ((minimum_iff _ _).mp mb p))
  have positive : 0<cutLength o.capacity a.edge := by
    apply Nat.pos_of_ne_zero
    intro z
    have same := (cutLength_zero_iff _ _).mp z a.f minPin
    have priced := a.priced
    simp [lengthOf,same,(siteDist_eq_zero _ _).mpr rfl] at priced
  apply no_pass hn hm a.edge (archive a.edge a.ordinary (by rw [a.one]; decide) positive)
    a.ordinary a.one a.red a.blue a.f a.priced a.banks a.color
  exact (UnitEdgeDecision.test_correct o.capacity a.edge a.red a.blue a.f _
    (BoundedQuery.exact_value (G:=tagNetwork a.edge a.red a.blue) hn hm) (pinned_minmax _ hn hm) a.color).mp a.passed

private theorem cannot_exit {o : Output n m} (T : View o.graph o.capacity)
    (core : ∀ f∈minimizers T.graph T.capacity,∀ v,CutParity.Ordinary T.graph v → CoreSite (f.val v))
    (fail : Noncore o) : False := by
  obtain ⟨j,jEq⟩ := T.cover fail.edge (by rw [fail.eligible.2]; decide)
  have ord := fail.eligible.1
  rw [←jEq,IsOrdinaryEdge,←endpoint₁,←endpoint₂] at ord
  let f := T.restrictPin fail.pin
  have min := T.restrict_min fail.pin fail.cheapest
  apply fail.outside
  rw [←jEq,←endpoint₁,←endpoint₂]
  exact ⟨core f min _ ((T.ordinary _).mpr ord.1),core f min _ ((T.ordinary _).mpr ord.2)⟩

/-- Transfer the cached stopping certificate to the normalized component
network. Its only new value queries are made by `View.boundary`, in one
batch support search shared by the component table. -/
theorem View.of_archive {o : Output n m} (T : View o.graph o.capacity) (hn : 2≤n) (hm : 2≤m)
    (unit : ∀ i,o.capacity i≤1)
    (degrees : ∀ v,CutParity.Ordinary o.graph v → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (loops : PhysicalForks.Loopless o.graph o.capacity) (eu : InnerEuler o.graph o.capacity)
    (base : ℕ) (cost : ∀ J, Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (boundary : Boundary o) : PositiveSweep.Correct T.capacity (.frozen (T.boundary (by omega) (by omega)).1) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  have val : prices pn pm o.graph o.capacity=base := base_eq pn pm cost
  have stops (v) (Q : FourFork o.graph o.capacity v) : queryScan (prices pn pm) (prices pn pm o.graph o.capacity) Q=none :=
    val ▸ closed v Q
  cases boundary with
  | noncore b => exact (cannot_exit T (T.core_of_closed hn hm unit degrees loops (prices pn pm)
      (fun _ => BoundedQuery.exact_value pn pm) stops) b).elim
  | frozen a =>
    apply T.frozen hn hm unit degrees loops eu stops
    cases h : (PositiveTagSelector.sweep hn hm o).value with
    | none => rfl
    | some tag => exact (no_tag pn pm o a tag).elim


/-- Data delivered to the solver of a normalized frozen network. All edge
capacities equal one, including on parallel edges. The actual batch returns
the stated number of queries. -/
structure FrozenInput (H : Network n m) (d : Fin H.nE→ℕ) (base : ℕ) where
  normal : UnitFour H d
  one : ∀ i,d i=1
  core : ∀ p∈minimizers H d,∀ v,CutParity.Ordinary H v → CoreSite (p.val v)
  attained : ∀ J, Optimal H d J → (base:ℝ)=2*value J
  cut : List (Fin H.nE)
  calls : ℕ
  call_bound : calls≤cut.length+1
  correct : PositiveSweep.Correct d (.frozen cut)
  loopless : PhysicalForks.Loopless H d
  closed : ∀ (pn : 0<n) (pm : 0<m) x,∀ Q : FourFork H d x,queryScan (prices pn pm) base Q=none

/-- Quotient by zero-price ordinary links on the compact physical IDs. -/
def FrozenInput.index {H : Network n m} {d : Fin H.nE→ℕ} {base} (x : FrozenInput H d base) :
    FrozenComponentIndex.Index H d := FrozenComponentIndex.build d (fun i => by rw [x.one]; decide) x.cut x.correct

abbrev Finish (n m k : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  FrozenInput H d base → Answer H d k

abbrev FinishClosed (n m k : ℕ) (hn : 0<n) (hm : 0<m) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  FrozenInput H d base → (∀ x,∀ Q : FourFork H d x,queryScan (prices hn hm) base Q=none) → Answer H d k

/-- Return the certified local answer and an additional result of that same solve. -/
abbrev FinishObserved (n m k : ℕ) (hn : 0<n) (hm : 0<m) (α : Type*) :=
  (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) → FrozenInput H d base →
    (∀ x,∀ Q : FourFork H d x,queryScan (prices hn hm) base Q=none) → Answer H d k × α

/-- Work measured at the unique regular leaf, including its physical
boundary pricing calls. The answer and every counter use one batch result. -/
structure RegularReport (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  answer : Answer G c k
  setupOps : ℕ
  boundaryCalls : ℕ
  readOps : ℕ
  boundaryOps : ℕ

/-- Pass the actual failed fork scan to the compact solver without solving
a single additional split objective. -/
def regularMeterObservedAt {α : Type*} (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (finish : (T : View o.graph o.capacity) → FrozenInput T.graph T.capacity base → Answer T.graph T.capacity k × α) : RegularReport o.graph o.capacity k × α :=
  let prep := prepare o.graph o.capacity
  let T := prep.value
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let measured := T.boundaryWithWork pn pm
  let batch := measured.value
  let norm := T.normal unit shape
  have off : PhysicalForks.Loopless o.graph o.capacity := by
    intro v i pos eq
    exact noloop i pos ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)
  have val : prices pn pm o.graph o.capacity=base := base_eq pn pm cost
  have retained := T.core_of_closed hn hm unit shape off (prices pn pm) (fun _ => BoundedQuery.exact_value pn pm)
    (fun v Q => val ▸ closed v Q)
  have stop (x : Fin T.graph.nV) (Q : FourFork T.graph T.capacity x) : queryScan (prices pn pm) base Q=none := by
    have eq := T.scan_eq (prices pn pm) (fun _ => BoundedQuery.exact_value pn pm) Q
    rw [←T.scalar_eq (prices pn pm) (fun _ => BoundedQuery.exact_value pn pm),val] at eq
    exact eq.symm.trans (closed _ _)
  let data : FrozenInput T.graph T.capacity base :=
    ⟨norm.1,norm.2,retained,(fun J opt => (cost _ (T.optimal pn pm opt)).trans (congrArg (2*·) (T.value_eq J))),
      batch.1,batch.2,T.boundary_calls pn pm,T.of_archive hn hm unit shape off eu base cost closed archive,
      fun _ j p eq => off _ _ p ((T.endpoints j).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq)),fun _ _ => stop⟩
  let result := finish T data
  let answer := result.1
  (⟨T.recover pn pm answer,prep.ops,batch.2,answer.val.length+(answer.val.map fun z => z.1.steps.length).sum,measured.ops⟩,
    result.2)

/-- Adapt an ordinary frozen callback to the concrete compact view. -/
def regularMeterObservedClosed {α : Type*} (hn : 2≤n) (hm : 2≤m) (finish : FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2) : RegularReport o.graph o.capacity k × α :=
  regularMeterObservedAt hn hm o unit eu base cost closed archive shape noloop
    fun T data => finish T.graph T.capacity base data (data.closed (by omega) (by omega))

/-- Run the closed finish and retain every arithmetic counter. -/
def regularMeterFullClosed (hn : 2≤n) (hm : 2≤m) (finish : FinishClosed n m k (by omega : 0<n) (by omega : 0<m)) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2) : RegularReport o.graph o.capacity k :=
  (regularMeterObservedClosed hn hm (fun H d b data stop => (finish H d b data stop,()))
    o unit eu base cost closed archive shape noloop).1

/-- Return the compact answer and the three original accounting fields. -/
def regularMeterClosed (hn : 2≤n) (hm : 2≤m) (finish : FinishClosed n m k (by omega : 0<n) (by omega : 0<m)) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2) : Answer o.graph o.capacity k × ℕ × ℕ × ℕ :=
  let r := regularMeterFullClosed hn hm finish o unit eu base cost closed archive shape noloop
  (r.answer,r.setupOps,r.boundaryCalls,r.readOps)

/-- Backwards-compatible projection for solvers using the frozen cut alone. -/
def regularMeter (hn : 2≤n) (hm : 2≤m) (finish : Finish n m k) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2) :=
  regularMeterClosed hn hm (fun H d b input _ => finish H d b input) o unit eu base cost closed archive shape noloop

/-- Finish one physical leaf once its loop and degree conditions are known. -/
def regular (hn : 2≤n) (hm : 2≤m) (finish : Finish n m k) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2) : Answer o.graph o.capacity k :=
  (regularMeter hn hm finish o unit eu base cost closed archive shape noloop).1

/-- Adapt a compact frozen solver to the physical mixed driver. The cached
objective is shared; output routes keep the pre-compaction physical IDs. -/
def archiveLeaf (hn : 2≤n) (hm : 2≤m) (finish : Finish n m k) (otherwise : FrozenBatchGrid.Leaf hn hm k) :
    FrozenBatchGrid.Leaf hn hm k := fun o unit eu base cost closed archive =>
  if shape : ∀ v, (∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4 then
    if noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2 then
      regular hn hm finish o unit eu base cost closed archive shape noloop
    else otherwise o unit eu base cost closed archive
  else otherwise o unit eu base cost closed archive

end Multiflow.DoubleClique.Island.LiveCore
