import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreArchive

/-! At the regular stopping state, find the full frozen boundary in batches.
Different minimizing labels can expose different subsets in a batch, but
the final set of physical edge IDs is fixed. Keep the observed number of
rounded queries and the operations of the batches that actually ran. -/
namespace Multiflow.DoubleClique.Island.RoundedLiveCore
open OptimizedPricing AlgorithmArithmeticSparse BatchPriceQuery
open LiveCore PersistentForkLoop ForkValueScan PureTagResume ForkGridPhase GeneratorAssembly
open FrozenColorCache FrozenBatchPhase FrozenBatchSelector
open private probeTable tab_eq from Multiflow.Complexity.Arithmetic.DoubleCliqueBoundaryPriceWork
open private ordinaryList from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m k : ℕ} {G : Network n m}

open ScopedFrozenBins.Rounded (LabelFee)

private def label (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (extra : LabelFee n m := fun _ _ => 0) : Work (Pinned G) :=
  let table := probeTable c U
  let d := fun i : Fin G.nE => table[i.val]
  let answer := RoundedPositiveCalls.labels hn hm d
  ⟨answer.value,answer.ops+extra G d⟩

private theorem label_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (extra : LabelFee n m := fun _ _ => 0) :
    (label hn hm c U extra).value = (RoundedPositiveCalls.labels hn hm (BatchPriceQuery.probe c U)).value := by
  unfold label
  dsimp only
  rw [tab_eq]

private def aux (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    ℕ → Finset (Fin G.nE) → optParam (LabelFee n m) (fun _ _ => 0) → Work (Finset (Fin G.nE) × ℕ)
  | 0,_,_ => ⟨(∅,0),0⟩
  | fuel+1,U,extra =>
    if U=∅ then ⟨(∅,0),0⟩ else
      let run := label hn hm c U extra
      let charge := run.ops+12*(G.nE+1)^2
      let A := exposed U run.value
      if A=∅ then ⟨(∅,1),charge⟩ else
        let tail := aux hn hm c fuel (U \ A) extra
        ⟨(A∪tail.value.1,tail.value.2+1),charge+tail.ops⟩

private theorem aux_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (fuel : ℕ) (U : Finset (Fin G.nE))
    (extra : LabelFee n m := fun _ _ => 0) :
    (aux hn hm c fuel U extra).value=scanAux (fun d => (RoundedPositiveCalls.labels hn hm d).value) c fuel U := by
  induction fuel generalizing U with
  | zero => rfl
  | succ fuel ih =>
    by_cases empty : U=∅
    · simp [aux,scanAux,empty]
    · by_cases stop : exposed U ((RoundedPositiveCalls.labels hn hm (probe c U)).value)=∅ <;>
        simp [aux,scanAux,empty,label_eq,stop,ih]


private def boundary {c : Fin G.nE→ℕ} (T : View G c) (hn : 0<n) (hm : 0<m) (extra : LabelFee n m := fun _ _ => 0) :
    Work (List (Fin T.graph.nE) × ℕ) :=
  let owners := SparseNewton.Prepared.ownerTable T.graph
  let U := (ordinaryList T.graph owners.value).toFinset.filter (fun e => 0<T.capacity e)
  let scan := aux hn hm T.capacity U.card U extra
  let ids := (List.finRange T.graph.nE).filter (fun e => decide (e∈scan.value.1))
  ⟨(ids,scan.value.2),owners.ops+14*(T.graph.nE+1)^2+scan.ops⟩

private theorem boundary_value {c : Fin G.nE→ℕ} (T : View G c) (hn : 0<n) (hm : 0<m)
    (extra : LabelFee n m) : (boundary T hn hm extra).value=(boundary T hn hm).value := by
  let U := (ordinaryList T.graph (SparseNewton.Prepared.ownerTable T.graph).value).toFinset.filter (fun e => 0<T.capacity e)
  have same := (aux_eq hn hm T.capacity U.card U extra).trans (aux_eq hn hm T.capacity U.card U).symm
  exact congrArg (fun p => ((List.finRange T.graph.nE).filter (fun e => decide (e∈p.1)),p.2)) same

private theorem boundary_spec {c : Fin G.nE→ℕ} (T : View G c) (hn : 0<n) (hm : 0<m) :
    (boundary T hn hm).value.1=(T.boundary hn hm).1 ∧
      (boundary T hn hm).value.2≤(boundary T hn hm).value.1.length+1 := by
  let owners := SparseNewton.Prepared.ownerTable T.graph
  let U := (ordinaryList T.graph owners.value).toFinset.filter (fun e => 0<T.capacity e)
  have live (e) (h : e∈U) := (Finset.mem_filter.mp h).2
  let run := aux hn hm T.capacity U.card U
  have eqn : run.value = BatchPriceQuery.scan (fun d => (RoundedPositiveCalls.labels hn hm d).value) T.capacity U :=
    aux_eq hn hm T.capacity U.card U
  have spec := BatchPriceQuery.scan_correct _ (BoundedQuery.exact_value hn hm)
    (fun d => (RoundedPositiveCalls.labels hn hm d).value) (RoundedPositiveCalls.labels_minimize hn hm) T.capacity U live
  rw [←eqn] at spec
  have old := BoundedQuery.scan_correct hn hm T.capacity U live
  let qs := (List.finRange T.graph.nE).filter fun e => decide (e∈run.value.1)
  have listEq : qs.toFinset=run.value.1 := by ext e; simp [qs]
  have count : qs.length=(BatchPriceQuery.support T.capacity U).card :=
    (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm.trans (congrArg Finset.card (listEq.trans spec.1))
  refine ⟨?_,spec.2.trans_eq (congrArg (·+1) count.symm)⟩
  simp only [View.boundary,View.boundaryWithWork,BoundaryPriceWork.scan_eq]
  change ((List.finRange T.graph.nE).filter fun e => decide (e∈run.value.1)) =
    ((List.finRange T.graph.nE).filter fun e => decide (e∈(BoundedQuery.scan hn hm T.capacity U).1))
  rw [spec.1,old.1]

/-- Supply the rounded boundary and its own measured bill to the continuation. -/
def regularMeterObservedAt {α : Type*} (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (finish : (T : View o.graph o.capacity) → FrozenInput T.graph T.capacity base → Answer T.graph T.capacity k × α)
    (extra : LabelFee n m := fun _ _ => 0) : RegularReport o.graph o.capacity k × α :=
  let prep := prepare o.graph o.capacity
  let T := prep.value
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let measured := boundary T pn pm extra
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
  have sameBatch : batch=(boundary T pn pm).value := boundary_value T pn pm extra
  have size : batch.2≤batch.1.length+1 := by rw [sameBatch]; exact (boundary_spec T pn pm).2
  let data : FrozenInput T.graph T.capacity base :=
    ⟨norm.1,norm.2,retained,(fun J opt => (cost _ (T.optimal pn pm opt)).trans (congrArg (2*·) (T.value_eq J))),
      batch.1,batch.2,size,
      ((congrArg Prod.fst (boundary_value T pn pm extra)).trans (boundary_spec T pn pm).1).symm ▸ T.of_archive hn hm unit shape off eu base cost closed archive,
      fun _ j p eq => off _ _ p ((T.endpoints j).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq)),fun _ _ => stop⟩
  let result := finish T data
  let answer := result.1
  (⟨T.recover pn pm answer,prep.ops,batch.2,answer.val.length+(answer.val.map fun z => z.1.steps.length).sum,measured.ops⟩,
    result.2)

end Multiflow.DoubleClique.Island.RoundedLiveCore
