import Multiflow.Complexity.Recursion.DoubleCliqueWarmCleanup
import Multiflow.Complexity.Recursion.DoubleCliqueWarmBatchGrid
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates

/-! A single archive and local fork queue survive the entire physical
reduction, including loop and degree-two cleanup. A terminal archive
supplies the exact credits for every later warm phase. -/
namespace Multiflow.DoubleClique.Island.WarmArchiveGrid
open GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive FrozenBatchPhase FrozenBatchSelector ForkGridPhase ForkValueScan
open private sizes from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
open private base_eq attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m k S : ℕ} {α : Type} {positive : Prop} {family : α → Prop}

structure Charges where
  forks : ℕ := 0
  tags : ℕ := 0
  cleans : ℕ := 0
  batches : ℕ := 0
  calls : ℕ := 0
  forkOps : ℕ := 0
  selectorOps : ℕ := 0
  forkReadOps : ℕ := 0
  tagReadOps : ℕ := 0
  cleanupOps : ℕ := 0
  cleanupReadOps : ℕ := 0
  compactOps : ℕ := 0
  boundaryCalls : ℕ := 0
  boundaryOps : ℕ := 0
  compactReadOps : ℕ := 0

structure Receipt (α : Type) (positive : Prop) (family : α → Prop) (n m k S startup pending pot stored : ℕ) extends Charges where
  payload : α
  checked : family payload
  compact : compactOps≤9*(S+1)^2
  boundary : boundaryCalls≤S+1
  prices : boundaryOps≤15*(S+1)^2+boundaryCalls*BoundaryPriceWork.queryBudget S
  compactReads : positive → compactReadOps≤2*(k*S)
  edits : 2*(forks+tags)+cleans≤pot
  queue : calls≤3*pending+12*forks+6*tags+6*cleans
  credits : batches+stored≤S+tags+cleans+startup
  scan : forkOps≤calls*ForkTagPhases.rate S
  selector : selectorOps≤batches*visitBudget S+(tags+cleans+startup)*setupBudget S
  reads : forkReadOps≤forks*TagGridPhase.readRate n m k S
  tagReads : tagReadOps≤tags*TagGridPhase.tagRate n m k S
  cleanup : cleanupOps≤(cleans+1)*(96*S^2)
  cleanupReads : cleanupReadOps≤cleans*(128*(k+1)*S^2)

private def stopped {pot stored setup compact probes prices steps : ℕ} (payload : α) (tested : family payload)
    (compactPay : compact≤9*(S+1)^2) (calls : probes≤S+1)
    (boundary : prices≤15*(S+1)^2+probes*BoundaryPriceWork.queryBudget S) (reads : positive → steps≤2*(k*S))
    (cost : setup≤96*S^2) (ids : stored≤S) : Receipt α positive family n m k S 0 0 pot stored :=
  { cleanupOps:=setup,compactOps:=compact,boundaryCalls:=probes,boundaryOps:=prices,compactReadOps:=steps,
    payload:=payload,checked:=tested,compact:=compactPay,boundary:=calls,prices:=boundary,compactReads:=reads,
    edits:=by simp,queue:=by simp,credits:=by simpa,scan:=by simp,selector:=by simp,
    reads:=by simp,tagReads:=by simp,cleanup:=by simpa,cleanupReads:=by simp }

private def restart {pot next stored pending setup read : ℕ} (t : Receipt α positive family n m k S 1 pending next stored)
    (fall : next<pot) (len : pending≤2) (inspect : setup≤96*S^2) (unwind : read≤128*(k+1)*S^2) :
    Receipt α positive family n m k S 0 0 pot stored := by
  let fees : Charges := {t.toCharges with cleans:=t.cleans+1,cleanupOps:=t.cleanupOps+setup,cleanupReadOps:=t.cleanupReadOps+read}
  refine ⟨fees,t.payload,t.checked,t.compact,t.boundary,t.prices,t.compactReads,?_,?_,?_,t.scan,?_,t.reads,t.tagReads,?_,?_⟩
  · have := t.edits; change 2*(t.forks+t.tags)+(t.cleans+1)≤pot; omega
  · have := t.queue; change t.calls≤3*0+12*t.forks+6*t.tags+6*(t.cleans+1); omega
  · have := t.credits; change t.batches+stored≤S+t.tags+(t.cleans+1)+0; omega
  · simpa only [fees,Nat.add_zero,Nat.add_assoc] using t.selector
  · exact (Nat.add_le_add t.cleanup inspect).trans_eq (Nat.succ_mul ..).symm
  · exact (Nat.add_le_add t.cleanupReads unwind).trans_eq (Nat.succ_mul ..).symm

private def accumulate {G : Network n m} {c : Fin G.nE→ℕ} {pending stored : ℕ}
    (r : WarmBatchGrid.Run G c k S pending stored (Receipt α positive family n m k S 0 0)) :
    Receipt α positive family n m k S 1 pending (ForkTagPotential.size G c) stored := by
  let a := r.out
  let t := r.leafData
  let fees : Charges := {t.toCharges with
    forks:=a.forks+t.forks,tags:=a.tags+t.tags,batches:=r.batches+t.batches,calls:=a.forkCalls+t.calls,
    forkOps:=a.forkOps+t.forkOps,selectorOps:=a.selectorOps+t.selectorOps,
    forkReadOps:=a.forkReadOps+t.forkReadOps,tagReadOps:=a.tagReadOps+t.tagReadOps}
  refine ⟨fees,t.payload,t.checked,t.compact,t.boundary,t.prices,t.compactReads,?_,?_,?_,?_,?_,?_,?_,t.cleanup,t.cleanupReads⟩
  · have := r.edits; have := t.edits
    change 2*(a.forks+t.forks+(a.tags+t.tags))+t.cleans≤_
    dsimp only [a]; omega
  · have := r.calls; have := t.queue
    change a.forkCalls+t.calls≤3*pending+12*(a.forks+t.forks)+6*(a.tags+t.tags)+6*t.cleans
    dsimp only [a]; omega
  · have := r.credits; have := t.credits
    change r.batches+t.batches+stored≤S+(a.tags+t.tags)+t.cleans+1
    dsimp only [a]; omega
  · exact (Nat.add_le_add r.forks t.scan).trans_eq (Nat.add_mul ..).symm
  · exact (Nat.add_le_add r.selector t.selector).trans_eq (by dsimp only [fees,a,t]; ring)
  · exact (Nat.add_le_add r.reads t.reads).trans_eq (Nat.add_mul ..).symm
  · exact (Nat.add_le_add r.tagReads t.tagReads).trans_eq (Nat.add_mul ..).symm

abbrev Positive {pn : 0<n} {pm : 0<m} (finish : LiveCore.FinishObserved n m k pn pm α) : Prop :=
  ∀ H d base data stop,∀ z∈(finish H d base data stop).1.val,0<z.2

/-- A property checked on all eligible compact inputs can be read from
the final physical callback payload after arbitrarily many warm phases. -/
def Origin {pn : 0<n} {pm : 0<m} (finish : LiveCore.FinishObserved n m k pn pm α) (S : ℕ) (x : α) : Prop :=
  ∀ P : α → Prop, (∀ H d b data stop,1+H.nV+H.nE≤S → P (finish H d b data stop).2) → P x

private def drive (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α) :
    (fuel : ℕ) → (G : Network n m) → (c : Fin G.nE→ℕ) → (vs : List (Fin G.nV)) → (a : Archive G c) →
    (∀ e,c e≤1) → InnerEuler G c → WarmBatchGrid.FourBound G c → (base : ℕ) →
    (∀ J,Optimal G c J → (base:ℝ)=2*value J) → Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs →
    ForkTagPotential.size G c≤S → ForkTagPotential.size G c<fuel →
    UnitCleanup.Rows G c k × Receipt α (Positive finish) (Origin finish S) n m k S 1 vs.length (ForkTagPotential.size G c) a.ids.card
  | 0,_,_,_,_,_,_,_,_,_,_,_,impossible => False.elim (by omega)
  | f+1,G,c,vs,a,unit,eu,four,base,cost,cache,room,fuel => by
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let W := PureTagResume.prices pn pm
    let leaf : WarmBatchGrid.LeafWithin hn hm k (ForkTagPotential.size G c) (WarmBatchGrid.FourBound G c)
        (Receipt α (Positive finish) (Origin finish S) n m k S 0 0) := fun o archive ceiling shape u e value witness closed frozen => by
      have space := ceiling.trans room
      have parent : W o.graph o.capacity=value := base_eq pn pm witness
      have empty : Cached W o.graph o.capacity [] := fun x _ Q => parent ▸ closed x Q
      let scan := WarmCleanup.inspect pn pm hk S o.graph o.capacity archive u e (shape four) empty space
      match scan.result with
      | .ready normalized free =>
        let final := LiveCore.regularMeterObservedClosed hn hm finish o u e value witness closed frozen normalized free
        have sz : 1+o.graph.nV+o.graph.nE≤S := by
          unfold ForkTagPotential.size ForkPhaseSchedule.size at space; omega
        have card := archive.card_le.trans (show o.graph.nE≤S by omega)
        have bounds := LiveCore.regularMeterObservedClosed_setup hn hm finish o u e value witness closed frozen normalized free sz
        have read (pos : Positive finish) := (LiveCore.regularMeterObservedClosed_bounds hn hm hk finish pos
          o u e value witness closed frozen normalized free sz).2.2.2
        have checked : Origin finish S final.2 := by
          let T := (LiveCore.prepare o.graph o.capacity).value
          have within : 1+T.graph.nV+T.graph.nE≤S := by have v := (sizes T).1; have j := (sizes T).2; omega
          intro P all
          exact all T.graph T.capacity value _ _ within
        exact (final.1.answer,stopped final.2 checked bounds.1 bounds.2.1 bounds.2.2 read scan.paid card)
      | .next s =>
        have fall := s.drop
        let r := drive hn hm hk S finish f s.graph s.capacity s.queue s.archive s.unit s.even s.four value
          (attained pn pm (s.same.trans parent)) s.cache (fall.le.trans space) (by omega)
        let read := s.restore r.1
        let fees := restart r.2 fall s.length scan.paid read.paid
        exact (⟨read.paths,read.optimal⟩,s.ids ▸ fees)
    let run := WarmBatchGrid.solveWithin hn hm hk S G c vs a leaf unit eu base cost cache room
    exact (⟨run.out.answer.val,run.out.answer.property,run.out.positive⟩,accumulate run)

/-- Solve from scratch with one initial full queue, keeping its failures
and its retired edge IDs across all phase boundaries. -/
def solveObserved (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (four : WarmBatchGrid.FourBound G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :=
  let S := 1+G.nV+11*G.nE
  drive hn hm hk S finish (ForkTagPotential.size G c+1) G c (List.finRange G.nV) (Archive.empty G c)
    unit eu four base cost (fun v h => (h (List.mem_finRange v)).elim) (ForkTagPotential.unit_bound G c unit) (by omega)

def solveClosed (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishClosed n m k (by omega : 0<n) (by omega : 0<m)) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (four : WarmBatchGrid.FourBound G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :=
  solveObserved hn hm hk (fun H d b input stop => (finish H d b input stop,())) G c unit eu four base cost

def solve (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : LiveCore.Finish n m k) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (four : WarmBatchGrid.FourBound G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :=
  solveClosed hn hm hk (fun H d b input _ => finish H d b input) G c unit eu four base cost

end Multiflow.DoubleClique.Island.WarmArchiveGrid
