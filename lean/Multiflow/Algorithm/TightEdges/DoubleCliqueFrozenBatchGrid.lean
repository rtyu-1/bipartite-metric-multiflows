import Multiflow.Complexity.Recursion.DoubleCliqueWarmBatchGrid

/-! Construct an optimal grid stock by alternating the physical fork queue
and the archived batch selector. The leaf receives a concrete noncore pin
or a certificate for every positive ordinary slot. Both kinds of reversible
edit are unwound on the same recursion that counts their queries. -/
namespace Multiflow.DoubleClique.Island.FrozenBatchGrid
open GeneratorAssembly FrozenEdgeArchive FrozenBatchSelector FrozenBatchPhase ForkGridPhase
open PersistentForkLoop ForkValueScan ForkPhaseWork ForkTagPhases OptimizedPricing EdgePriceQuery
variable {n m k : ℕ}

abbrev Leaf (hn : 2≤n) (hm : 2≤m) (k : ℕ) := (o : Output n m) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k

/-- A terminal callback inside a larger terminating schedule can reuse the
exact potential ceiling of the invoking physical graph. -/
abbrev FourBound (G : Network n m) (c : Fin G.nE→ℕ) := ∀ x,CutParity.Ordinary G x → degree G c x≤4

abbrev LeafWithin (hn : 2≤n) (hm : 2≤m) (k limit : ℕ) (start : Prop) (α : Type) := (o : Output n m) →
  ForkTagPotential.size o.graph o.capacity≤limit → (start → FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k × α

def boundedLeaf (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (universal : EulerBound n m k) : Leaf hn hm k :=
  fun o _ eu base cost _ _ => BoundedGridSearch.solveAtValue hk o.capacity base cost (universal o.graph o.capacity eu)

structure Run (G : Network n m) (c : Fin G.nE→ℕ) (k S pending stored : ℕ) (α : Type := Unit) where
  out : TagGridPhase.Report G c k
  batches : ℕ
  edits : 2*(out.forks+out.tags)≤ForkTagPotential.size G c
  calls : out.forkCalls≤3*pending+12*out.forks+6*out.tags
  forks : out.forkOps≤out.forkCalls*ForkTagPhases.rate S
  credits : batches+stored≤S+out.tags+1
  selector : out.selectorOps≤batches*visitBudget S+(out.tags+1)*setupBudget S
  reads : out.forkReadOps≤out.forks*TagGridPhase.readRate n m k S
  tagReads : out.tagReadOps≤out.tags*TagGridPhase.tagRate n m k S
  leafData : α

private def forgetTerminal {G : Network n m} {c : Fin G.nE→ℕ} {S pending stored : ℕ} {α : Type}
    (r : WarmBatchGrid.Run G c k S pending stored (fun _ _ => α)) : Run G c k S pending stored α :=
  ⟨r.out,r.batches,(Nat.le_add_right _ _).trans r.edits,r.calls,r.forks,
    r.credits.trans (Nat.add_le_add_right (Nat.add_le_add_right r.archiveBound _) _),
    r.selector,r.reads,r.tagReads,r.leafData⟩

/-- A bounded callback sees the actual initial potential, including when
the last phase follows an arbitrary mixture of forks and color edits. -/
def solveWithin {α : Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (leaf : LeafWithin hn hm k (ForkTagPotential.size G c) (FourBound G c) α) (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :=
  let S := 1+G.nV+11*G.nE
  forgetTerminal (WarmBatchGrid.solveWithin (α:=fun _ _ => α) hn hm hk S G c (List.finRange G.nV)
    (Archive.empty G c) (fun o _ => leaf o) unit eu base cost
    (fun v absent => (absent (List.mem_finRange v)).elim) (ForkTagPotential.unit_bound G c unit))

/-- Start the archive empty and the physical fork queue full. -/
def solveAtValue (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :=
  solveWithin hn hm hk G c (fun o _ _ u e v a x b => (leaf o u e v a x b,())) unit eu base cost

/-- Cumulative charges of this concrete path-producing run, including all
failed positive tests, full stopping batches and both reverse path readers. -/
theorem solveAtValue_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    let S := 1+G.nV+11*G.nE
    let t := solveAtValue hn hm hk leaf G c unit eu base cost
    let r := t.out
    r.forkOps+r.selectorOps ≤ 9*S*ForkTagPhases.rate S+
        ((2*S+1)*visitBudget S+(S+1)*setupBudget S) ∧
      r.forkReadOps+r.tagReadOps≤r.forks*TagGridPhase.readRate n m k S+r.tags*TagGridPhase.tagRate n m k S := by
  let S := 1+G.nV+11*G.nE
  let t := solveAtValue hn hm hk leaf G c unit eu base cost
  have edit := t.edits.trans (ForkTagPotential.unit_bound G c unit)
  have call : t.out.forkCalls≤3*G.nV+12*t.out.forks+6*t.out.tags :=
    t.calls.trans_eq (congrArg (fun z => 3*z+12*t.out.forks+6*t.out.tags) (List.length_finRange (n:=G.nV)))
  have batches := t.credits
  change t.batches+0≤S+t.out.tags+1 at batches
  change 2*(t.out.forks+t.out.tags)≤S at edit
  have V : G.nV≤S := by dsimp only [S]; omega
  have calls : t.out.forkCalls≤9*S := by omega
  have scans : t.batches≤2*S+1 := by omega
  have phases : t.out.tags+1≤S+1 := by omega
  exact ⟨Nat.add_le_add (t.forks.trans (Nat.mul_le_mul_right _ calls))
    (t.selector.trans (Nat.add_le_add (Nat.mul_le_mul_right _ scans) (Nat.mul_le_mul_right _ phases))),
    Nat.add_le_add t.reads t.tagReads⟩

end Multiflow.DoubleClique.Island.FrozenBatchGrid
