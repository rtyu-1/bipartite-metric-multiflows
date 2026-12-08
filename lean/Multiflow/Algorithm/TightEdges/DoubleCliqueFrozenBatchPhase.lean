import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchSelector
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenEdgeArchive

/-! Join a newly selected batch to the stable physical archive. Untested
slots at the end of a regular visit have zero optimal price. -/
namespace Multiflow.DoubleClique.Island.FrozenBatchPhase
open PersistentForkLoop ForkTagPhases FrozenBatchSelector FrozenEdgeArchive FrozenColorCache OptimizedPricing
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ}

inductive Boundary (o : Output n m) where
  | noncore (witness : Noncore o)
  | frozen (all : ∀ j,IsOrdinaryEdge o.graph j → 0<o.capacity j → 0<cutLength o.capacity j → Frozen o.capacity j)

def setupBudget (S : ℕ) := 12*(S+1)^2+S*S

structure Read (hn : 2≤n) (hm : 2≤m) (o : Output n m) (a : Archive o.graph o.capacity) (S : ℕ) where
  next : Archive o.graph o.capacity
  tag : Option (TagAt hn hm o)
  reason : tag=none → Boundary o
  batches : ℕ
  ops : ℕ
  credits : batches+a.ids.card≤next.ids.card+1
  paid : ops≤batches*visitBudget S+setupBudget S

/-- The terminal owner table and archive membership are physical graph
operations. The quadratic overhead also covers building the finite
candidate set and merging the newly classified IDs. -/
def read (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀j,o.capacity j≤1) (eu : InnerEuler o.graph o.capacity)
    (a : Archive o.graph o.capacity) (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) : Read hn hm o a S := by
  let owners := SparseNewton.Prepared.ownerTable o.graph
  let es := (ordinaryList o.graph owners.value).toFinset
  let U := es.filter fun j => o.capacity j=1 ∧ j.val∉a.ids
  have eligible (j) : j∈U ↔ IsOrdinaryEdge o.graph j ∧ o.capacity j=1 ∧ j.val∉a.ids := by
    simp only [U,es,Finset.mem_filter,List.mem_toFinset]
    exact and_congr_left fun _ => ordinaryList_spec j
  let discovered := select hn hm o unit S room U (fun j h => ⟨((eligible j).mp h).1,((eligible j).mp h).2.1⟩)
  let safe j (h : j∈discovered.retired) := discovered.safe j h eu
  let next := a.add discovered.retired safe
  have count := a.add_card discovered.retired safe (fun j h => ((eligible j).mp (discovered.inSet h)).2.2)
  have charge := discovered.batch_le
  let setup := owners.ops+12*(o.graph.nE+1)^2
  refine ⟨next,discovered.tag,?_,discovered.batches,discovered.ops+setup,?_,?_⟩
  · intro stop
    match bad : discovered.noncore with
    | some w => exact .noncore w
    | none =>
      apply Boundary.frozen
      intro j ord live pos
      by_cases done : j.val∈a.ids
      · exact a.sound j done live
      · have one : o.capacity j=1 := (unit j).antisymm live
        exact safe j (discovered.complete stop bad j ((eligible j).mpr ⟨ord,one,done⟩) pos)
  · change discovered.batches+a.ids.card≤(a.add discovered.retired safe).ids.card+1
    omega
  · apply Nat.add_le_add discovered.paid
    have terms := SparseNewton.QueryBudget.terminal_count o.graph
    have E : o.graph.nE≤S := by omega
    have V : o.graph.nV≤S := by omega
    have bill := (SparseNewton.Prepared.owner_table_ops o.graph).trans (Nat.mul_le_mul V (terms.trans V))
    have sq := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2)
    exact (Nat.add_le_add bill sq).trans_eq (Nat.add_comm ..)

end Multiflow.DoubleClique.Island.FrozenBatchPhase
