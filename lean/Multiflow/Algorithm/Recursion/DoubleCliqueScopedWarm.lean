import Multiflow.Algorithm.Recursion.DoubleCliqueRankedWarm
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreArchiveCredit

/-! Supply the actual compact frozen callback with the ordinary-edge mass
of its originating unit graph. This makes recursive bridge calls possible
without an exhaustion branch returning a separate solver. -/
namespace Multiflow.DoubleClique.Island.ScopedWarm
open GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan WarmArchiveGrid
open private base_eq attained F from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private stopped restart accumulate from Multiflow.Complexity.Recursion.DoubleCliqueWarmArchiveGrid
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private sizes row_volume from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m k S bound : ℕ} {α : Type}

abbrev Finish (n m k bound : ℕ) (α : Type) := (H : Network n m) → (d : Fin H.nE→ℕ) →
  (base : ℕ) → LiveCore.FrozenInput H d base → ForkTagPotential.mass H d≤bound → UnitCleanup.Rows H d k × α

def Origin (finish : Finish n m k bound α) (S : ℕ) (x : α) : Prop :=
  ∀ P : α → Prop, (∀ H d b input mass,1+H.nV+H.nE≤S → P (finish H d b input mass).2) → P x

/-- An observer can bound the number of frozen positive physical slots by
a function of the value returned by the same final callback. -/
def Covers (finish : Finish n m k bound α) (S : ℕ) (boundCut : α→ℕ) : Prop :=
  ∀ H d base input small, 1+H.nV+H.nE≤S → input.cut.length≤boundCut (finish H d base input small).2

/-- The same realized compact callback accounts for the archived physical
slots, boundary queries, and the loss in the bridge recursion score. -/
def End (finish : Finish n m k bound α) (S startup live score : ℕ) {pending pot stored : ℕ}
    (t : Receipt α True (Origin finish S) n m k S startup pending pot stored) : Prop :=
  ∃ (H : Network n m) (d : Fin H.nE→ℕ) (b : ℕ) (input : LiveCore.FrozenInput H d b)
      (small : ForkTagPotential.mass H d≤bound),
    1+H.nV+H.nE≤S ∧ t.payload=(finish H d b input small).2 ∧
    t.batches+live≤4*t.forks+t.tags+3*t.cleans+startup+input.cut.length ∧
    t.boundaryCalls≤ input.cut.length+1 ∧
    2*t.forks+t.tags+t.cleans+BridgeMassOrder.score H d≤score ∧ input.cut.Nodup

private def ignoreScore {cap : ℕ} (finish : Finish n m k bound α) : RankedWarm.Finish n m k bound cap α :=
  fun H d b input small _ => finish H d b input small

private def retainOrigin {startup pending pot stored : ℕ} {P Q : α→Prop}
    (t : Receipt α True P n m k S startup pending pot stored) (ok : Q t.payload) :
    Receipt α True Q n m k S startup pending pot stored :=
  ⟨t.toCharges,t.payload,ok,t.compact,t.boundary,t.prices,t.compactReads,t.edits,t.queue,t.credits,t.scan,t.selector,
    t.reads,t.tagReads,t.cleanup,t.cleanupReads⟩

/-- Run the mixed edit and cleanup phase with inherited pending vertices,
cached failed queries, and the scalar of its current physical graph. -/
def resume (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) α) :=
  let r := RankedWarm.resume hn hm hk S G c vs a normal base cost cache room (ignoreScore finish)
  let ok : Origin finish S r.2.payload := fun P condition => r.2.checked P
    (fun H d b x mass score dim => condition H d b x mass dim)
  (r.1,retainOrigin r.2 ok)

theorem resume_actual (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) α)
    : End finish S 1 a.live.card (BridgeMassOrder.score G c)
      (resume hn hm hk S G c vs a normal base cost cache room finish).2 :=
  by
    obtain ⟨H,d,b,x,small,_,dim,results,visits,prices,score,nd⟩ :=
      RankedWarm.resume_actual hn hm hk S G c vs a normal base cost cache room (ignoreScore finish)
    exact ⟨H,d,b,x,small,dim,results,visits,prices,score,nd⟩

theorem resume_credit (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) α)
    (visits : Bool) (pay : α→ℕ) (covers : Covers finish S pay) :
    let t := (resume hn hm hk S G c vs a normal base cost cache room finish).2
    t.batches+(if visits then t.boundaryCalls else 0)+a.live.card ≤
      4*t.forks+t.tags+3*t.cleans+1+pay t.payload+(if visits then pay t.payload+1 else 0) := by
  let t := (resume hn hm hk S G c vs a normal base cost cache room finish).2
  obtain ⟨H,d,b,x,small,dim,out,tries,calls,spent,_⟩ := resume_actual hn hm hk S G c vs a normal base cost cache room finish
  have price : x.cut.length≤pay t.payload := out.symm ▸ covers H d b x small dim
  change t.batches+a.live.card≤4*t.forks+t.tags+3*t.cleans+1+x.cut.length at tries
  change t.boundaryCalls≤x.cut.length+1 at calls
  change t.batches+(if visits then t.boundaryCalls else 0)+a.live.card≤
    4*t.forks+t.tags+3*t.cleans+1+pay t.payload+(if visits then pay t.payload+1 else 0)
  cases visits <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem resume_prices (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) α)
    (pay : α→ℕ) (covers : Covers finish S pay) :
    let t := (resume hn hm hk S G c vs a normal base cost cache room finish).2
    t.forkOps+t.selectorOps+t.boundaryOps ≤
      (3*vs.length+12*t.forks+6*t.tags+6*t.cleans)*ForkTagPhases.rate S+
      (4*t.forks+t.tags+3*t.cleans+2+2*pay t.payload)*FrozenBatchSelector.visitBudget S+
      (t.tags+t.cleans+1)*FrozenBatchPhase.setupBudget S+15*(S+1)^2 := by
  let t := (resume hn hm hk S G c vs a normal base cost cache room finish).2
  have cut := resume_credit hn hm hk S G c vs a normal base cost cache room finish true pay covers
  change t.batches+t.boundaryCalls+a.live.card ≤ 4*t.forks+t.tags+3*t.cleans+1+pay t.payload+(pay t.payload+1) at cut
  have events : t.batches+t.boundaryCalls≤4*t.forks+t.tags+3*t.cleans+2+2*pay t.payload := by omega
  have fork := t.scan.trans (Nat.mul_le_mul_right _ t.queue)
  have probes := Nat.mul_le_mul_right (FrozenBatchSelector.visitBudget S) events
  rw [Nat.add_mul] at probes
  have visit : BoundaryPriceWork.queryBudget S≤FrozenBatchSelector.visitBudget S := by
    have mono := allowance_mono (show S≤S+4 by omega)
    unfold BoundaryPriceWork.queryBudget FrozenBatchSelector.visitBudget
    omega
  have boundary := t.prices.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.boundaryCalls visit) _)
  have sel := t.selector
  change t.forkOps+t.selectorOps+t.boundaryOps≤
    (3*vs.length+12*t.forks+6*t.tags+6*t.cleans)*ForkTagPhases.rate S+
    (4*t.forks+t.tags+3*t.cleans+2+2*pay t.payload)*FrozenBatchSelector.visitBudget S+
    (t.tags+t.cleans+1)*FrozenBatchPhase.setupBudget S+15*(S+1)^2
  omega

/-- The compact callback is invoked only at an ordinary mass no greater
than that of this physical unit input. -/
def run (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (finish : Finish n m k (ForkTagPotential.mass G c) α) :=
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := 1+G.nV+11*G.nE
  let first := F pn pm G c
  let r := resume hn hm hk S G c (List.finRange G.nV) (Archive.empty G c) normal first.value
    (attained pn pm rfl) (fun v h => (h (List.mem_finRange v)).elim) (ForkTagPotential.unit_bound G c normal.1) finish
  (r.1,r.2,first.ops)

theorem run_credit (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (finish : Finish n m k (ForkTagPotential.mass G c) α) (pay : α→ℕ) (covers : Covers finish (1+G.nV+11*G.nE) pay) :
    let t := (run hn hm hk G c normal finish).2.1
    t.batches≤4*t.forks+t.tags+3*t.cleans+1+pay t.payload := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := 1+G.nV+11*G.nE
  let first := F pn pm G c
  have credit := resume_credit hn hm hk S G c (List.finRange G.nV) (Archive.empty G c) normal first.value
    (attained pn pm rfl) (fun v h => (h (List.mem_finRange v)).elim) (ForkTagPotential.unit_bound G c normal.1)
    finish false pay covers
  simpa only [run, Nat.add_zero, Bool.false_eq_true, if_false, Archive.live, Archive.empty, Finset.empty_sdiff, Finset.card_empty]
    using credit

end Multiflow.DoubleClique.Island.ScopedWarm
