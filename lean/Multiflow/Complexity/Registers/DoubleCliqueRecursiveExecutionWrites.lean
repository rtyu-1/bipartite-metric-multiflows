import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites
import Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver

/-! Expand each rounded price in the archive reader's ordered visit log into
its Newton operations. The reader's exact charge then separates these writes
from scalar readout and edge handling, including the batches that fail. -/
namespace Multiflow.DoubleClique.RecursiveExecutionWrites

open Island Island.PersistentForkLoop Island.FrozenEdgeArchive Island.RoundedPositiveCalls
open OptimizedPricing SparseNewton GeneratorRootBits RecursiveInputRegisters
open SelectorPriceVisits (Event readVisits)
open private scanWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private output from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
variable {n m : ℕ}

/-- A local marking event makes no price query. Every other event keeps its
actual queried graph and capacity vector together. -/
def writes {o : Output n m} (e : Event o) : List ℚ :=
  match e.query with
  | none => []
  | some q => PricingRunWrites.events q.1 q.2

/-- Scalar readout and the local edge work charged alongside each Newton call. -/
def otherOps {o : Output n m} : Event o → ℕ
  | .batch _ => 128*(QueryBudget.graphSize o.graph)^2+8*(o.graph.nE+1)^2+(3*(o.graph.nE+1)+4)
  | .corner e red blue _ => 128*(QueryBudget.graphSize (tagNetwork (G:=o.graph) e red blue))^2+2
  | .mark => 3

private theorem one_charge {o : Output n m} (hn : 0<n) (hm : 0<m) (e : Event o) :
    e.charge hn hm = (writes e).length + otherOps e := by
  cases e with
  | mark => rfl
  | batch U =>
    simp only [Event.charge, writes, Event.query, otherOps, labels, PricingRunWrites.events_length,
      RoundedScalar.charge, Nat.add_assoc] <;> rfl
  | corner e red blue flag =>
    simp only [Event.charge, writes, Event.query, otherOps, PricingRunWrites.events_length,
      RoundedScalar.charge, Nat.add_assoc] <;> rfl

private theorem lengths {o : Output n m} (hn : 0<n) (hm : 0<m) (log : List (Event o)) :
    (log.map (Event.charge hn hm)).sum = (log.flatMap writes).length + (log.map otherOps).sum := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, one_charge, ih]
    omega

/-- The left side is the production reader, including preparation of the
terminal owner table and the exclusion of retired physical edges. -/
theorem read_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ j,o.capacity j≤1)
    (eu : InnerEuler o.graph o.capacity) (a : Archive o.graph o.capacity)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    let log := readVisits hn hm o a
    (RoundedPositiveCalls.read hn hm o unit eu a S room).ops =
      (log.flatMap writes).length + (log.map otherOps).sum +
      ((Prepared.ownerTable o.graph).ops+12*(o.graph.nE+1)^2) := by
  dsimp only
  rw [SelectorPriceVisits.read_charge, lengths]

/-- Every write in this archive run inherits its width bound from the
original capacities, including queries on successive smaller edge sets. -/
theorem after_scan {a b : ℕ} {G : Network a b} {c : Fin G.nE→ℕ} {hn : 0<a} {hm : 0<b} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (reached : FrameHistory root frame) (J : Network frame.red frame.blue) (z : Fin J.nE→ℕ)
    (ceiling : ForkTagPotential.size J z≤1+frame.graph.nV+11*frame.graph.nE) (unit : ∀ e,z e≤1)
    (base : ℕ) (pending : List (Fin J.nV)) :
    let pr : 0<frame.red := by have := frame.largeRed; omega
    let pb : 0<frame.blue := by have := frame.largeBlue; omega
    let o := output J z (scanWork (RoundedWarmBatchGrid.forkPrice pr pb) base J z pending).value.calls
    let ha : 2≤frame.red := by have := frame.largeRed; omega
    let hb : 2≤frame.blue := by have := frame.largeBlue; omega
    ∀ archive : Archive o.graph o.capacity, ∀ v∈(readVisits ha hb o archive).flatMap writes,
      InputPolynomial.numdenWidth v≤W := by
  dsimp only
  intro archive v mem
  obtain ⟨event,_,written⟩ := List.mem_flatMap.mp mem
  cases h : event.query with
  | none => simp [writes,h] at written
  | some q =>
    have probe := SelectorPriceVisits.after_fork (frame:=frame) ceiling unit base pending event q h
    exact PricingRunWrites.recursive stages root initial reached probe v (by simpa only [writes,h] using written)

/-- At the production bridge callback, the history that is passed to the
child supplies the original-input bound for each identified price query
of that child. The work value includes its returned rows and its charge. -/
theorem bridge_call {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
    {hn : 0<n} {hm : 0<m} {W N fuel : ℕ} (stages : RoundedRunBounds.Stages hn hm G c W)
    {root parent : RootCall}
    (initial : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    (short : BridgeMassOrder.score parent.graph parent.capacity < fuel+1)
    (frame : RecursivePriceScope.Frame N parent.graph parent.capacity) (history : FrameHistory root parent)
    (next : RoundedMixed.FrameContinuation root N fuel) (rank : ℕ)
    (smaller : rank < BridgeMassOrder.score parent.graph parent.capacity) (queue : ℕ)
    {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b) (d : Fin J.nE→ℕ)
    (normal : UnitFour J d) (one : ∀j,d j=1)
    (seed : BridgeGateQueue.Seed (by omega : 0<a) (by omega : 0<b) J d)
    (eq : BridgeMassOrder.score J d=rank) (width : 1+J.nV+11*J.nE≤20*(rank+1))
    (pending : seed.vs.length≤queue) :
    ∃ (childShort : BridgeMassOrder.score J d < fuel) (childFrame : RecursivePriceScope.Frame N J d)
      (seen : FrameHistory root ⟨a,b,ha,hb,J,d,normal⟩),
      RoundedMixed.bridgeNext short frame history next rank smaller queue ha hb J d normal one seed eq width pending =
        next ha hb J d normal seed childShort childFrame seen ∧
      ∀ {r s : ℕ} {H : Network r s} {t : Fin H.nE → ℕ},
        RootProbe ⟨a,b,ha,hb,J,d,normal⟩ H t → PricingRunWrites.Endpoint H t W := by
  obtain ⟨cs,cf,seen,_,_,_,_,same⟩ := RoundedMixed.bridgeNext_spec short frame history next rank smaller queue
    ha hb J d normal one seed eq width pending
  refine ⟨cs,cf,seen,same,?_⟩
  intro r s H t probe
  exact ⟨PricingRunWrites.events_length H t,PricingRunWrites.recursive stages root initial seen probe⟩

end Multiflow.DoubleClique.RecursiveExecutionWrites
