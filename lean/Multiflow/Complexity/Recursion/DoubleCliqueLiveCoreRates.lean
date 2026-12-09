import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreArchive
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! Final compact frozen pricing, isolated-vertex/edge preparation and
physical row recovery at the same outer size bound as the warm phase. -/
namespace Multiflow.DoubleClique.Island.LiveCore
open ForkValueScan FrozenBatchPhase PersistentForkLoop OptimizedPricing PositiveTagSelector GeneratorAssembly
open private ordinaryList from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
variable {n m k S : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private theorem sizes (T : View G c) : T.graph.nV≤G.nV ∧ T.graph.nE≤G.nE := by
  exact ⟨by simpa using Fintype.card_le_of_injective _ T.vertex.injective,
    by simpa using Fintype.card_le_of_injective _ T.edge.injective⟩

theorem prepare_at_size (G : Network n m) (c : Fin G.nE→ℕ) (room : 1+G.nV+G.nE≤S) :
    (prepare G c).ops≤9*(S+1)^2 := by
  have V : G.nV≤S := by omega
  have E : G.nE≤S := by omega
  have t := (SparseNewton.QueryBudget.terminal_count G).trans V
  have cap := prepare_ops G c
  calc
    _ ≤ _ := cap
    _ ≤ S*S+2*S+S*(2+2*S)+2*S*(S+1)+S*(S+1) := by gcongr
    _ ≤ _ := by nlinarith

theorem View.boundary_ops (T : View G c) (hn : 0<n) (hm : 0<m) (unit : ∀ e,c e≤1)
    (room : 1+G.nV+G.nE≤S) :
    (T.boundaryWithWork hn hm).ops≤15*(S+1)^2+(T.boundary hn hm).2*BoundaryPriceWork.queryBudget S := by
  let o : PersistentForkLoop.Output n m := ⟨T.graph,T.capacity,[],[],0⟩
  let owners := SparseNewton.Prepared.ownerTable T.graph
  let U := (ordinaryList T.graph owners.value).toFinset.filter (fun e => 0<T.capacity e)
  let run := BoundaryPriceWork.scan hn hm T.capacity U
  obtain ⟨v,e⟩ := sizes T
  have E : T.graph.nE≤S := by omega
  have V : T.graph.nV≤S := by omega
  have terms := (SparseNewton.QueryBudget.terminal_count T.graph).trans V
  have tax : owners.ops≤S*S := (SparseNewton.Prepared.owner_table_ops _).trans (Nat.mul_le_mul V terms)
  have fees : run.ops≤run.value.2*BoundaryPriceWork.queryBudget S :=
    BoundaryPriceWork.scan_ops hn hm T.capacity (fun j => unit (T.edge j)) U (by omega)
  have shown := Nat.add_le_add tax (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2))
  change owners.ops+14*(T.graph.nE+1)^2+run.ops≤15*(S+1)^2+run.value.2*BoundaryPriceWork.queryBudget S
  exact Nat.add_le_add (shown.trans (by nlinarith)) fees

theorem View.boundary_call_bound (T : View G c) (hn : 0<n) (hm : 0<m) :
    (T.boundary hn hm).2≤G.nE+1 := by
  apply (T.boundary_calls hn hm).trans (Nat.add_le_add_right _ 1)
  rw [T.boundary_eq]
  exact (List.length_filter_le _ _).trans (List.length_finRange.le.trans (sizes T).2)

private theorem row_volume (hk : 0<k) (ps : Counts G) (positive : ∀ z∈ps,0<z.2) (unit : ∀e,c e≤1)
    (fit : Feasible G c (interpret k ps)) : ps.length+(ps.map (fun z => z.1.steps.length)).sum≤2*(k*G.nE) := by
  have mass : CornerReadWork.visits (CornerCopyRead.copies ps)≤k*G.nE := by
    rw [CornerReadWork.visits_eq_load hk]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge_cap hk ps unit fit e)
  have rows := (rows_le ps positive).trans ((CornerReadWork.copies_length _).trans mass)
  have steps (qs : Counts G) (pos : ∀ z∈qs,0<z.2) :
      (qs.map (fun z => z.1.steps.length)).sum ≤ CornerReadWork.visits (CornerCopyRead.copies qs) := by
    induction qs with
    | nil => exact le_rfl
    | cons z qs ih =>
      have tail := ih (fun a ha => pos a (.tail _ ha))
      change z.1.steps.length+_ ≤ CornerReadWork.visits (List.replicate z.2 z.1++CornerCopyRead.copies qs)
      simp only [CornerReadWork.visits,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,smul_eq_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos z List.mem_cons_self)) tail
  have walk := (steps ps positive).trans mass
  omega

theorem regularMeterObservedClosed_setup {α : Type*} (hn : 2≤n) (hm : 2≤m) (finish : FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (PureTagResume.prices (by omega : 0<n)
      (by omega : 0<m)) base Q=none) (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (room : 1+o.graph.nV+o.graph.nE≤S) :
    let final := (regularMeterObservedClosed hn hm finish o unit eu base cost closed archive shape noloop).1
    final.setupOps≤9*(S+1)^2 ∧ final.boundaryCalls≤S+1 ∧
      final.boundaryOps ≤
        15*(S+1)^2+final.boundaryCalls*BoundaryPriceWork.queryBudget S := by
  let T := (prepare o.graph o.capacity).value
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  exact ⟨prepare_at_size _ _ room,(T.boundary_call_bound pn pm).trans (by omega),T.boundary_ops pn pm unit room⟩

theorem regularMeterObservedClosed_bounds {α : Type*} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (positive : ∀ H d base data stop,∀ z∈(finish H d base data stop).1.val,0<z.2) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (PureTagResume.prices (by omega : 0<n)
      (by omega : 0<m)) base Q=none) (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (room : 1+o.graph.nV+o.graph.nE≤S) :
    let final := (regularMeterObservedClosed hn hm finish o unit eu base cost closed archive shape noloop).1
    final.setupOps≤9*(S+1)^2 ∧ final.boundaryCalls≤S+1 ∧
      final.boundaryOps ≤
        15*(S+1)^2+final.boundaryCalls*BoundaryPriceWork.queryBudget S ∧ final.readOps≤2*(k*S) := by
  let T := (prepare o.graph o.capacity).value
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  have E : T.graph.nE≤S := (sizes T).2.trans (by omega)
  have volume (d : FrozenInput T.graph T.capacity base)
      (stop : ∀ x,∀ Q : FourFork T.graph T.capacity x,queryScan (PureTagResume.prices pn pm) base Q=none) :
      (finish T.graph T.capacity base d stop).1.val.length+
        ((finish T.graph T.capacity base d stop).1.val.map (fun z => z.1.steps.length)).sum≤2*(k*S) :=
    (row_volume hk _ (positive T.graph T.capacity base d stop) d.normal.1 (finish T.graph T.capacity base d stop).1.property.1).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ E))
  obtain ⟨setup,calls,boundary⟩ := regularMeterObservedClosed_setup hn hm finish o unit eu base cost closed archive shape noloop room
  exact ⟨setup,calls,boundary,volume _ _⟩

theorem regularMeterFullClosed_bounds (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : FinishClosed n m k (by omega : 0<n) (by omega : 0<m))
    (positive : ∀ H d base data stop,∀ z∈(finish H d base data stop).val,0<z.2) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (PureTagResume.prices (by omega : 0<n)
      (by omega : 0<m)) base Q=none) (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (room : 1+o.graph.nV+o.graph.nE≤S) :
    let final := regularMeterFullClosed hn hm finish o unit eu base cost closed archive shape noloop
    final.setupOps≤9*(S+1)^2 ∧ final.boundaryCalls≤S+1 ∧
      final.boundaryOps ≤
        15*(S+1)^2+final.boundaryCalls*BoundaryPriceWork.queryBudget S ∧ final.readOps≤2*(k*S) :=
  regularMeterObservedClosed_bounds hn hm hk (fun H d b data stop => (finish H d b data stop,()))
    positive o unit eu base cost closed archive shape noloop room

theorem regularMeterClosed_bounds (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : FinishClosed n m k (by omega : 0<n) (by omega : 0<m))
    (positive : ∀ H d base data stop,∀ z∈(finish H d base data stop).val,0<z.2) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (PureTagResume.prices (by omega : 0<n)
      (by omega : 0<m)) base Q=none) (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (room : 1+o.graph.nV+o.graph.nE≤S) :
    let final := regularMeterClosed hn hm finish o unit eu base cost closed archive shape noloop
    let T := (prepare o.graph o.capacity).value
    final.2.1≤9*(S+1)^2 ∧ final.2.2.1≤S+1 ∧
      (T.boundaryWithWork (by omega : 0<n) (by omega : 0<m)).ops ≤
        15*(S+1)^2+final.2.2.1*BoundaryPriceWork.queryBudget S ∧ final.2.2.2≤2*(k*S) :=
  regularMeterFullClosed_bounds hn hm hk finish positive o unit eu base cost closed archive shape noloop room

theorem regularMeter_bounds (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : Finish n m k)
    (positive : ∀ H d base data,∀ z∈(finish H d base data).val,0<z.2) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (PureTagResume.prices (by omega : 0<n)
      (by omega : 0<m)) base Q=none) (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (room : 1+o.graph.nV+o.graph.nE≤S) :
    let final := regularMeter hn hm finish o unit eu base cost closed archive shape noloop
    let T := (prepare o.graph o.capacity).value
    final.2.1≤9*(S+1)^2 ∧ final.2.2.1≤S+1 ∧
      (T.boundaryWithWork (by omega : 0<n) (by omega : 0<m)).ops ≤
        15*(S+1)^2+final.2.2.1*BoundaryPriceWork.queryBudget S ∧ final.2.2.2≤2*(k*S) :=
  regularMeterClosed_bounds hn hm hk (fun H d b input _ => finish H d b input)
    (fun H d b input _ => positive H d b input) o unit eu base cost closed archive shape noloop room

end Multiflow.DoubleClique.Island.LiveCore
