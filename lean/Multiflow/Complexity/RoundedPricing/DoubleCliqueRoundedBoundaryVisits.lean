import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedBoundaryWork
import Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds

/-! Enumerate the capacity vectors tested when a warm frame finishes
compacting its graph. Only nonempty batches issue a rounded price query. -/
namespace Multiflow.DoubleClique.Island.RoundedLiveCore
open OptimizedPricing BatchPriceQuery LiveCore GeneratorRootBits RecursiveInputRegisters
open FrozenEdgeArchive
open private boundary aux label from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore
open private tab_eq from Multiflow.Complexity.Arithmetic.DoubleCliqueBoundaryPriceWork
open private ordinaryList from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m}

private def batch {ι : Type} [DecidableEq ι] (next : Finset ι → Finset ι × ℕ) :
    ℕ → Finset ι → List (Finset ι)
  | 0,_ => []
  | i+1,U =>
    if U=∅ then [] else
      let A := (next U).1
      if A=∅ then [U] else U :: batch next i (U \ A)

private def tick (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) :=
  let run := label hn hm c U
  (exposed U run.value,run.ops+12*(G.nE+1)^2)

private def fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s : Finset (Fin G.nE)) :=
  (RoundedScalar.report hn hm (BatchPriceQuery.probe c s)).ops+12*(G.nE+1)^2

private theorem one_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s : Finset (Fin G.nE)) :
    (tick hn hm c s).2 = fee hn hm c s := by
  unfold tick label
  dsimp only
  rw [tab_eq]
  rfl

private theorem batch_spec {ι : Type} [DecidableEq ι] (next : Finset ι → Finset ι × ℕ)
    (read : ℕ → Finset ι → ℕ × ℕ)
    (zero : ∀ U, read 0 U = (0,0))
    (succ : ∀ i U, read (i+1) U = if U=∅ then (0,0) else
      let q := next U
      if q.1=∅ then (1,q.2) else
        let tail := read i (U \ q.1)
        (tail.1+1,q.2+tail.2)) (i : ℕ) (U : Finset ι) :
    read i U = ((batch next i U).length, ((batch next i U).map (fun s => (next s).2)).sum) := by
  induction i generalizing U with
  | zero => exact zero U
  | succ i ih =>
    rw [succ,batch]
    by_cases d : U=∅
    · simp only [if_pos d,List.length_nil,List.map_nil,List.sum_nil]
    · by_cases b : (next U).1=∅
      · simp only [if_neg d,if_pos b,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero]
      · simp only [if_neg d,if_neg b,ih,List.length_cons,List.map_cons,List.sum_cons]

private def visited (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) := batch (tick hn hm c)

private theorem aux_cost (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (fuel : ℕ) (U : Finset (Fin G.nE)) :
    (aux hn hm c fuel U).value.2 = (visited hn hm c fuel U).length ∧
      (aux hn hm c fuel U).ops = ((visited hn hm c fuel U).map (fee hn hm c)).sum := by
  let read := fun i s => ((aux hn hm c i s).value.2,(aux hn hm c i s).ops)
  have succ (i : ℕ) (s : Finset (Fin G.nE)) : read (i+1) s = if s=∅ then (0,0) else
      let q := tick hn hm c s
      if q.1=∅ then (1,q.2) else
        let tail := read i (s \ q.1)
        (tail.1+1,q.2+tail.2) := by
    dsimp only [read,tick]
    rw [aux]
    by_cases empty : s=∅
    · simp only [if_pos empty]
    · by_cases stop : exposed s (label hn hm c s).value=∅
      · simp only [if_neg empty,if_pos stop]
      · simp only [if_neg empty,if_neg stop]
  have got := batch_spec (tick hn hm c) read (fun _ => rfl) succ fuel U
  have fees : (fun s => (tick hn hm c s).2) = fee hn hm c := funext (one_fee hn hm c)
  rw [fees] at got
  exact ⟨congrArg Prod.fst got,congrArg Prod.snd got⟩

def endSets (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :=
  let U := (ordinaryList G (SparseNewton.Prepared.ownerTable G).value).toFinset.filter (fun e => 0<c e)
  visited hn hm c U.card U

theorem boundary_events {c : Fin G.nE→ℕ} (T : View G c) (hn : 0<n) (hm : 0<m) :
    let batches := endSets hn hm T.graph T.capacity
    let actual := boundary T hn hm
    actual.value.2 = batches.length ∧
      actual.ops = (SparseNewton.Prepared.ownerTable T.graph).ops+14*(T.graph.nE+1)^2+
        (batches.map (fee hn hm T.capacity)).sum := by
  let U := (ordinaryList T.graph (SparseNewton.Prepared.ownerTable T.graph).value).toFinset.filter
    (fun e => 0<T.capacity e)
  have got := aux_cost hn hm T.capacity U.card U
  exact ⟨got.1,congrArg (fun v => _+14*(T.graph.nE+1)^2+v) got.2⟩

open ScopedFrozenBins.Rounded (LabelFee)
open private boundary_value from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore

private theorem label_payment (hn : 0<n) (hm : 0<m) (extra : LabelFee n m)
    (c : Fin G.nE→ℕ) (s : Finset (Fin G.nE)) :
    (label hn hm c s extra).ops=(label hn hm c s).ops+extra G (BatchPriceQuery.probe c s) := by
  unfold label
  dsimp only
  rw [tab_eq,Nat.add_zero]

private theorem aux_payment (hn : 0<n) (hm : 0<m) (extra : LabelFee n m)
    (c : Fin G.nE→ℕ) (fuel : ℕ) (U : Finset (Fin G.nE)) :
    (aux hn hm c fuel U extra).ops=(aux hn hm c fuel U).ops+
      ((visited hn hm c fuel U).map (fun s => extra G (BatchPriceQuery.probe c s))).sum := by
  induction fuel generalizing U with
  | zero => rfl
  | succ i ih =>
    have same : (label hn hm c U extra).value=(label hn hm c U).value := rfl
    unfold visited
    rw [batch]
    by_cases empty : U=∅
    · simp only [aux,if_pos empty,List.map_nil,List.sum_nil,Nat.add_zero]
    · let A := exposed U (label hn hm c U).value
      by_cases stop : A=∅
      · change exposed U (label hn hm c U).value=∅ at stop
        simp only [aux,tick,if_neg empty,same,stop,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          Nat.add_zero,label_payment hn hm extra]
        omega
      · change ¬exposed U (label hn hm c U).value=∅ at stop
        simp only [aux,tick,if_neg empty,same,if_neg stop,List.map_cons,List.sum_cons,label_payment hn hm extra]
        have later := ih (U \ A)
        dsimp only [A,visited] at later
        rw [later]
        ac_rfl

theorem boundary_fee {c : Fin G.nE→ℕ} (T : View G c) (hn : 0<n) (hm : 0<m) (extra : LabelFee n m) :
    let qs := endSets hn hm T.graph T.capacity
    let plain := boundary T hn hm
    let charged := boundary T hn hm extra
    charged.value=plain.value ∧ charged.ops=plain.ops+
      (qs.map (fun s => extra T.graph (BatchPriceQuery.probe T.capacity s))).sum := by
  let U := (ordinaryList T.graph (SparseNewton.Prepared.ownerTable T.graph).value).toFinset.filter (fun e => 0<T.capacity e)
  refine ⟨boundary_value ..,?_⟩
  have bump := aux_payment hn hm extra T.capacity U.card U
  dsimp only [boundary,endSets]
  change _+_+(aux hn hm T.capacity U.card U extra).ops=(_+_+(aux hn hm T.capacity U.card U).ops)+_
  rw [bump]
  ac_rfl

open PersistentForkLoop ForkValueScan PureTagResume ForkGridPhase FrozenColorCache FrozenBatchPhase FrozenBatchSelector
/-- Perturbing only the scalar backend at the regular endpoint preserves the
recovered paths, continuation output and scan count. Its work changes by
the fees of the actual final batch sequence. -/
theorem regular_fee {α : Type*} (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀ i,o.capacity i≤1) (eu : InnerEuler o.graph o.capacity) (base : ℕ)
    (cost : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,queryScan (prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (archive : Boundary o)
    (shape : ∀ v,(∀ t,v≠o.graph.terminal t) → degree o.graph o.capacity v=0 ∨ degree o.graph o.capacity v=4)
    (noloop : ∀ i,0<o.capacity i → (o.graph.edge i).1≠(o.graph.edge i).2)
    (finish : (T : View o.graph o.capacity) → FrozenInput T.graph T.capacity base → Answer T.graph T.capacity k × α)
    (extra : LabelFee n m) :
    let real := regularMeterObservedAt hn hm o unit eu base cost closed archive shape noloop finish extra
    let plain := regularMeterObservedAt hn hm o unit eu base cost closed archive shape noloop finish
    let T := (prepare o.graph o.capacity).value
    let qs := endSets (by omega : 0<n) (by omega : 0<m) T.graph T.capacity
    real=({plain.1 with boundaryOps := plain.1.boundaryOps+
      (qs.map (fun s => extra T.graph (BatchPriceQuery.probe T.capacity s))).sum},plain.2) := by
  let T := (prepare o.graph o.capacity).value
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  have valueEq := (boundary_fee T pn pm extra).1
  have opsEq := (boundary_fee T pn pm extra).2
  dsimp only [T] at valueEq opsEq
  simp only [regularMeterObservedAt,valueEq,opsEq]

/-- For each actual final compact graph, every rounded Newton write from
every tested boundary batch fits the original input polynomial. -/
theorem final_registers :
    ∃ A k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (J : Network a b) (z : Fin J.nE→ℕ)
      (root : RootCall),
      (root∈generalCalls ha hb J z ∨ ∃ even : InnerEuler J z,
        root∈finishCalls ha hb J z even (RoundedOriginalSolver.certificate ha hb z)) →
      ∀ {f : RootCall}, FrameHistory root f →
      ∀ {S : ℕ} (out : RoundedRankedWarm.Charges f.red f.blue S f.graph f.capacity),
        let x := out.endpoint.out
        let pn : 0<f.red := by have := f.largeRed; omega
        let pm : 0<f.blue := by have := f.largeBlue; omega
        ∀ U∈endSets pn pm x.graph x.cap, PricingRunWrites.Endpoint x.graph (probe x.cap U)
          (A*(InputPolynomial.input J z)^k) := by
  obtain ⟨A,k,get⟩ := PricingRunWrites.original
  refine ⟨A,k,?_⟩
  intro a b ha hb J z root live f h S out
  dsimp only
  intro U _
  let x := out.endpoint.out
  exact (get ha hb J z).2 root live h (.connected x.data x.cheaper (.batch U))

end Multiflow.DoubleClique.Island.RoundedLiveCore
