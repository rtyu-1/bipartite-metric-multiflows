import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCore
import Multiflow.Complexity.Arithmetic.DoubleCliqueBoundaryPriceWork
import Multiflow.Algorithm.Recursion.DoubleCliqueRecursiveEntry

/-! Reuse the failed physical tests after deleting isolated vertices and
zero slots. The three scalar queries at each compact fork have exactly
their old physical values. -/
namespace Multiflow.DoubleClique.Island.LiveCore.View
open ForkValueScan PositiveEdgeStep EdgePriceQuery OptimizedPricing
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private star chords bill_split from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} (T : View G c)

private theorem endpoint₁ (j : Fin T.graph.nE) : T.vertex (T.graph.edge j).1=(G.edge (T.edge j)).1 :=
  congrArg Prod.fst (T.endpoints j)
private theorem endpoint₂ (j : Fin T.graph.nE) : T.vertex (T.graph.edge j).2=(G.edge (T.edge j)).2 :=
  congrArg Prod.snd (T.endpoints j)

/-- Read a compact fork back on its four original active edge IDs. -/
def originalFork {v : Fin T.graph.nV} (Q : FourFork T.graph T.capacity v) : FourFork G c (T.vertex v) where
  ordinary := (T.ordinary _).mp Q.ordinary
  arm := Q.arm.trans T.edge
  neighbor i := T.vertex (Q.neighbor i)
  live i := Q.live i
  away i flat := Q.away i (T.vertex.injective flat)
  joined i := by
    rcases Q.joined i with h|h
    · exact Or.inl ((T.endpoints _).symm.trans (congrArg (Prod.map T.vertex T.vertex) h))
    · exact Or.inr ((T.endpoints _).symm.trans (congrArg (Prod.map T.vertex T.vertex) h))
  cover e p ends := by
    obtain ⟨j,rfl⟩ := T.cover e p
    rw [←T.endpoint₁,←T.endpoint₂,T.vertex.injective.eq_iff,T.vertex.injective.eq_iff] at ends
    obtain ⟨i,eq⟩ := Q.cover j p ends
    exact ⟨i,congrArg T.edge eq⟩

private theorem bill_eq (a : Pinned G) (b : Pinned T.graph) (agree : ∀ v,a.val (T.vertex v)=b.val v) :
    bill c a=bill T.capacity b := by
  have equality : (bill c a:ℝ) = (bill T.capacity b:ℝ) := by
    rw [bill_cast,bill_cast,T.cost_of_pins a b agree]
  exact_mod_cast equality

private theorem min_eq {H J : Network n m} {d : Fin H.nE→ℕ} {e : Fin J.nE→ℕ}
    (W : ValueOracle n m) (exactW : ∀ G, ExactValue G (W G))
    (down : ∀ a : Pinned H,∃ b : Pinned J,bill d a=bill e b)
    (up : ∀ b : Pinned J,∃ a : Pinned H,bill d a=bill e b) : W H d=W J e := by
  obtain ⟨a,ma,va⟩ := exactW H d
  obtain ⟨b,mb,vb⟩ := exactW J e
  obtain ⟨p,pc⟩ := up b
  obtain ⟨q,qc⟩ := down a
  exact va.trans ((((minimum_iff _ _).mp ma p).trans_eq pc).antisymm
    (((minimum_iff _ _).mp mb q).trans_eq qc.symm)) |>.trans vb.symm

theorem scalar_eq (W : ValueOracle n m) (exactW : ∀ G, ExactValue G (W G)) :
    W G c=W T.graph T.capacity := min_eq W exactW
      (fun a => ⟨T.restrictPin a,T.bill_eq _ _ (fun _ => rfl)⟩)
      (fun b => ⟨T.extendPin b,T.bill_eq _ _ (T.extend_at b)⟩)

private theorem query_bill {v : Fin T.graph.nV} (Q : FourFork T.graph T.capacity v) (i : Fin 3)
    (a : Pinned G) (b : Pinned T.graph) (agree : ∀ v,a.val (T.vertex v)=b.val v) :
    bill (queryCapacity ((T.originalFork Q).permuted (permutation i))) a=
      bill (queryCapacity (Q.permuted (permutation i))) b := by
  let A := (T.originalFork Q).permuted (permutation i)
  let B := Q.permuted (permutation i)
  have p := bill_split A a
  have q := bill_split B b
  have s : star A a=star B b := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg₂ siteDist (agree _) (agree _)
  have z : chords A a=chords B b := by
    unfold chords
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg₂ siteDist (agree _) (agree _)
  rw [s,z,T.bill_eq _ _ agree] at p
  exact Nat.add_right_cancel (p.trans q.symm)

/-- All three compact pairing values and the cached parent value agree. -/
theorem scan_eq (W : ValueOracle n m) (exactW : ∀ G, ExactValue G (W G))
    {v : Fin T.graph.nV} (Q : FourFork T.graph T.capacity v) :
    queryScan W (W G c) (T.originalFork Q)=queryScan W (W T.graph T.capacity) Q := by
  unfold queryScan
  rw [T.scalar_eq W exactW]
  apply congrArg (choose _)
  funext i
  exact min_eq W exactW (fun a => ⟨T.restrictPin a,T.query_bill Q i _ _ (fun _ => rfl)⟩)
    (fun b => ⟨T.extendPin b,T.query_bill Q i _ _ (T.extend_at b)⟩)

private theorem loopless (old : PhysicalForks.Loopless G c) : PhysicalForks.Loopless T.graph T.capacity := by
  intro v j p eq
  exact old _ _ p ((T.endpoints j).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq))

theorem core_of_closed (hn : 2≤n) (hm : 2≤m) (unit : ∀ i,c i≤1)
    (degrees : ∀ v,CutParity.Ordinary G v → degree G c v=0 ∨ degree G c v=4)
    (loops : PhysicalForks.Loopless G c) (W : ValueOracle n m) (exactW : ∀ G, ExactValue G (W G))
    (closed : ∀ v,∀ D : FourFork G c v,queryScan W (W G c) D=none) :
    ∀ f ∈ minimizers T.graph T.capacity,∀ v,CutParity.Ordinary T.graph v → CoreSite (f.val v) := by
  obtain ⟨normal,one⟩ := T.normal unit degrees
  have noLoop := T.loopless loops
  apply ForkCoreScan.core_after_tests hn hm _ normal one (fun v _ => noLoop v) W exactW
  intro v ord
  let Q := PhysicalForks.atVertex T.graph T.capacity normal noLoop v ord
  exact ⟨Q,(T.scan_eq W exactW Q).symm.trans (closed _ _)⟩


theorem restrict_min (a : Pinned G) (m : a∈minimizers G c) : T.restrictPin a∈minimizers T.graph T.capacity := by
  apply (mem_minimizers _ _).mpr
  intro b
  rw [T.restrict_cost,←T.extend_cost]
  exact (mem_minimizers _ _).mp m _

theorem extend_min (b : Pinned T.graph) (m : b∈minimizers T.graph T.capacity) :
    T.extendPin b∈minimizers G c := by
  apply (mem_minimizers _ _).mpr
  intro a
  rw [T.extend_cost,←T.restrict_cost a]
  exact (mem_minimizers _ _).mp m _

theorem cut_zero_iff (e : Fin T.graph.nE) : cutLength c (T.edge e)=0 ↔ cutLength T.capacity e=0 := by
  rw [cutLength_zero_iff,cutLength_zero_iff]
  constructor
  · intro all b mb
    have h := all (T.extendPin b) (T.extend_min b mb)
    rwa [←T.endpoint₁,←T.endpoint₂,T.extend_at,T.extend_at] at h
  · intro all a ma
    have h := all (T.restrictPin a) (T.restrict_min a ma)
    change a.val (T.vertex (T.graph.edge e).1)=a.val (T.vertex (T.graph.edge e).2) at h
    rwa [T.endpoint₁,T.endpoint₂] at h

private theorem color_eq (F : Stock T.graph) (j : Fin T.graph.nE) (b : Bool) :
    tagColorLoad (T.stock F) (T.edge j) (fun p => terminalBlue p.src) b =
      tagColorLoad F j (fun p => terminalBlue p.src) b := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change (if (T.route a.1).uses (T.edge j)=true ∧ terminalBlue a.1.src=b then (1:ℝ) else 0)*a.2+_ =
      (if a.1.uses j=true ∧ terminalBlue a.1.src=b then (1:ℝ) else 0)*a.2+_
    rw [T.uses]
    exact congrArg (_+·) ih

/-- Batch the final compact price support once. Its physical query counter
and the edge IDs are returned by the same scan. -/
def boundaryWithWork (hn : 0<n) (hm : 0<m) : AlgorithmArithmeticSparse.Work (List (Fin T.graph.nE) × ℕ) :=
  let owners := SparseNewton.Prepared.ownerTable T.graph
  let U := (ordinaryList T.graph owners.value).toFinset.filter (fun e => 0<T.capacity e)
  let scan := BoundaryPriceWork.scan hn hm T.capacity U
  let ids := (List.finRange T.graph.nE).filter (fun e => decide (e∈scan.value.1))
  ⟨(ids,scan.value.2),owners.ops+14*(T.graph.nE+1)^2+scan.ops⟩

def boundary (hn : 0<n) (hm : 0<m) : List (Fin T.graph.nE) × ℕ := (T.boundaryWithWork hn hm).value

theorem boundary_eq (hn : 0<n) (hm : 0<m) :
    let o : PersistentForkLoop.Output n m := ⟨T.graph,T.capacity,[],[],0⟩
    let batch := PositiveTagSelector.frozenBoundary hn hm o
    T.boundary hn hm=((List.finRange T.graph.nE).filter (fun e => decide (e∈batch.1)),batch.2) := by
  simp only [boundary,boundaryWithWork,BoundaryPriceWork.scan_eq]
  rfl

private theorem boundary_mem (hn : 0<n) (hm : 0<m) (e : Fin T.graph.nE) :
    e∈(T.boundary hn hm).1 ↔ IsOrdinaryEdge T.graph e ∧ 0<T.capacity e ∧ 0<cutLength T.capacity e := by
  rw [T.boundary_eq]
  let o : PersistentForkLoop.Output n m := ⟨T.graph,T.capacity,[],[],0⟩
  change e∈(List.finRange o.graph.nE).filter (fun j => decide (j∈(PositiveTagSelector.frozenBoundary hn hm o).1)) ↔ _
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    (PositiveTagSelector.frozenBoundary_spec hn hm o).1,BatchPriceQuery.support,PositiveTagSelector.frozenInput,
    Finset.mem_filter,List.mem_toFinset,ordinaryList_spec,and_assoc]
  rfl

theorem boundary_calls (hn : 0<n) (hm : 0<m) : (T.boundary hn hm).2≤(T.boundary hn hm).1.length+1 := by
  rw [T.boundary_eq]
  let o : PersistentForkLoop.Output n m := ⟨T.graph,T.capacity,[],[],0⟩
  let b := PositiveTagSelector.frozenBoundary hn hm o
  have eq : ((List.finRange T.graph.nE).filter (fun e => decide (e∈b.1))).toFinset=b.1 := by ext i; simp
  have uniq := (List.nodup_finRange T.graph.nE).filter (fun e => decide (e∈b.1))
  have count : ((List.finRange T.graph.nE).filter (fun e => decide (e∈b.1))).length=b.1.card := by
    exact (List.toFinset_card_of_nodup uniq).symm.trans (congrArg Finset.card eq)
  change b.2≤((List.finRange T.graph.nE).filter (fun e => decide (e∈b.1))).length+1
  rw [count]
  exact (PositiveTagSelector.frozenBoundary_spec hn hm o).2

/-- No fork or positive-candidate query is repeated. The original failed
sweep proves both half shares for every optimum on the compact network. -/
theorem frozen {o : PersistentForkLoop.Output n m} (T : View o.graph o.capacity)
    (hn : 2≤n) (hm : 2≤m) (unit : ∀ i,o.capacity i≤1)
    (degrees : ∀ v,CutParity.Ordinary o.graph v → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (loops : PhysicalForks.Loopless o.graph o.capacity) (eu : InnerEuler o.graph o.capacity)
    (closed : ∀ v,∀ D : FourFork o.graph o.capacity v,
      queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m))
        (PureTagResume.prices (by omega : 0<n) (by omega : 0<m) o.graph o.capacity) D=none)
    (miss : (PositiveTagSelector.sweep hn hm o).value=none) :
    PositiveSweep.Correct T.capacity (.frozen (T.boundary (by omega) (by omega)).1) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  have core := T.core_of_closed hn hm unit degrees loops (PureTagResume.prices pn pm)
    (fun _ => BoundedQuery.exact_value pn pm) closed
  have half (F : Stock T.graph) (opt : Optimal T.graph T.capacity F) :
      PositiveSweep.HalfOn F (T.boundary pn pm).1 := by
    intro j mem
    obtain ⟨ord,p,cut⟩ := (T.boundary_mem pn pm j).mp mem
    have oo : IsOrdinaryEdge o.graph (T.edge j) := by
      rw [IsOrdinaryEdge,←T.endpoint₁,←T.endpoint₂]
      exact ⟨(T.ordinary _).mp ord.1,(T.ordinary _).mp ord.2⟩
    have pc : 0<cutLength o.capacity (T.edge j) := Nat.pos_of_ne_zero (fun eq => cut.ne' ((T.cut_zero_iff _).mp eq))
    have cs (a : Pinned o.graph) (m : a∈minimizers o.graph o.capacity) :
        CoreSite (a.val (o.graph.edge (T.edge j)).1) ∧ CoreSite (a.val (o.graph.edge (T.edge j)).2) := by
      rw [←T.endpoint₁,←T.endpoint₂]
      exact ⟨core _ (T.restrict_min a m) _ ord.1,core _ (T.restrict_min a m) _ ord.2⟩
    have shares := PositiveTagSelector.candidate_half hn hm o (T.edge j) oo ((unit _).antisymm p) eu cs pc
      (PositiveTagSelector.sweep_miss hn hm o miss _ oo) _ (T.optimal pn pm opt)
    simpa only [T.color_eq] using shares
  obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price T.capacity (pinned_minmax _ pn pm)
  exact ⟨T.boundary_mem pn pm,half,F,best,half F best,slack⟩

end Multiflow.DoubleClique.Island.LiveCore.View
