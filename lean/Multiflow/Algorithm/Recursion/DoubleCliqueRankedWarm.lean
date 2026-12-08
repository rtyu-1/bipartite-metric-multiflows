import Multiflow.Complexity.Recursion.DoubleCliqueWarmArchiveRun
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreArchiveCredit

/-! Supply the actual compact frozen callback with the ordinary-edge mass
of its originating unit graph. This makes recursive bridge calls possible
without an exhaustion branch returning a separate solver. -/
namespace Multiflow.DoubleClique.Island.RankedWarm
open GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan WarmArchiveGrid
open private base_eq attained F from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private stopped restart accumulate from Multiflow.Complexity.Recursion.DoubleCliqueWarmArchiveGrid
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private sizes row_volume from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m k S bound roof : ℕ} {α : Type}

abbrev Finish (n m k bound roof : ℕ) (α : Type) := (H : Network n m) → (d : Fin H.nE→ℕ) →
  (base : ℕ) → LiveCore.FrozenInput H d base → ForkTagPotential.mass H d≤bound → BridgeMassOrder.score H d≤roof → UnitCleanup.Rows H d k × α

def Origin (finish : Finish n m k bound roof α) (S : ℕ) (x : α) : Prop :=
  ∀ P : α → Prop, (∀ H d b input mass score,1+H.nV+H.nE≤S → P (finish H d b input mass score).2) → P x

/-- The same realized compact callback accounts for the archived physical
slots, boundary queries, and the loss in the bridge recursion score. -/
def End (finish : Finish n m k bound roof α) (S startup live score : ℕ) {pending pot stored : ℕ}
    (t : Receipt α True (Origin finish S) n m k S startup pending pot stored) : Prop :=
  ∃ (H : Network n m) (d : Fin H.nE→ℕ) (b : ℕ) (input : LiveCore.FrozenInput H d b)
      (small : ForkTagPotential.mass H d≤bound) (edgeBound : BridgeMassOrder.score H d≤roof),
    1+H.nV+H.nE≤S ∧ t.payload=(finish H d b input small edgeBound).2 ∧
    t.batches+live≤4*t.forks+t.tags+3*t.cleans+startup+input.cut.length ∧
    t.boundaryCalls≤ input.cut.length+1 ∧
    2*t.forks+t.tags+t.cleans+BridgeMassOrder.score H d≤score ∧ input.cut.Nodup

private abbrev Retained {G : Network n m} {c : Fin G.nE→ℕ} (finish : Finish n m k bound roof α)
    (S startup : ℕ) (a : Archive G c) {pending pot stored : ℕ}
    (t : Receipt α True (Origin finish S) n m k S startup pending pot stored) :=
  End finish S startup a.live.card (BridgeMassOrder.score G c) t

private abbrev CheckedLeaf (hn : 2≤n) (hm : 2≤m) (S : ℕ) (finish : Finish n m k bound roof α)
    (G : Network n m) (c : Fin G.nE→ℕ) :=
  (o : Output n m) → (a : Archive o.graph o.capacity) →
  ForkTagPotential.size o.graph o.capacity≤ForkTagPotential.size G c →
  ForkTagPotential.mass o.graph o.capacity≤ForkTagPotential.mass G c →
  BridgeMassOrder.score o.graph o.capacity≤BridgeMassOrder.score G c →
  (WarmBatchGrid.FourBound G c → WarmBatchGrid.FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  FrozenBatchPhase.Boundary o →
  {r : Answer o.graph o.capacity k × Receipt α True (Origin finish S) n m k S 0 0
      (ForkTagPotential.size o.graph o.capacity) a.ids.card // Retained finish S 0 a r.2}

private def drive (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m) (caps : Fin root.nE→ℕ)
    (finish : Finish n m k bound (BridgeMassOrder.score root caps) α) :
    (fuel : ℕ) → (G : Network n m) → (c : Fin G.nE→ℕ) → (vs : List (Fin G.nV)) → (a : Archive G c) →
    (∀ e,c e≤1) → InnerEuler G c → WarmBatchGrid.FourBound G c → (base : ℕ) →
    (∀ J,Optimal G c J → (base:ℝ)=2*value J) → Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs →
    ForkTagPotential.size G c≤S → ForkTagPotential.mass G c≤bound → BridgeMassOrder.score G c≤BridgeMassOrder.score root caps → ForkTagPotential.size G c<fuel →
    {r : UnitCleanup.Rows G c k × Receipt α True (Origin finish S) n m k S 1 vs.length (ForkTagPotential.size G c) a.ids.card // Retained finish S 1 a r.2} := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs a unit eu four base cost cache room limit scoreRoom impossible
    exact False.elim (by omega)
  | succ f recur =>
    intro G c vs a unit eu four base cost cache room limit scoreRoom fuel
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let W := PureTagResume.prices pn pm
    let observed : CheckedLeaf hn hm S finish G c :=
      fun o archive ceiling mass scoreCeil shape u e value witness closed frozen => by
      have space := ceiling.trans room
      have parent : W o.graph o.capacity=value := base_eq pn pm witness
      have empty : Cached W o.graph o.capacity [] := fun x _ Q => parent ▸ closed x Q
      let scan := WarmCleanup.inspect pn pm hk S o.graph o.capacity archive u e (shape four) empty space
      match scan.result with
      | .ready normalized free =>
        let T := (LiveCore.prepare o.graph o.capacity).value
        have sz : 1+o.graph.nV+o.graph.nE≤S := by unfold ForkTagPotential.size ForkPhaseSchedule.size at space; omega
        have vsize := (sizes T).1
        have esize := (sizes T).2
        have dim : 1+T.graph.nV+T.graph.nE≤S := by omega
        have cap (U : LiveCore.View o.graph o.capacity) : ForkTagPotential.mass U.graph U.capacity≤bound :=
          (CleanupMass.compact_mass U).le.trans (mass.trans limit)
        have cheap (U : LiveCore.View o.graph o.capacity) : BridgeMassOrder.score U.graph U.capacity≤BridgeMassOrder.score root caps :=
          (BridgeMassOrder.compact_score o.capacity U).le.trans (scoreCeil.trans scoreRoom)
        let inner (U : LiveCore.View o.graph o.capacity) (x : LiveCore.FrozenInput U.graph U.capacity value) :=
          finish U.graph U.capacity value x (cap U) (cheap U)
        let final := LiveCore.regularMeterObservedAt hn hm o u e value witness closed frozen normalized free
          (fun U x => let y := inner U x; (⟨y.1.paths,y.1.optimal⟩,y.2))
        have checked : Origin finish S final.2 := fun _ accept => accept T.graph T.capacity value _ (cap T) (cheap T) dim
        have vol (x : LiveCore.FrozenInput T.graph T.capacity value) :=
          row_volume hk (inner T x).1.paths (inner T x).1.positive x.normal.1 (inner T x).1.optimal.1
        have read : final.1.readOps≤2*(k*S) := (vol _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : T.graph.nE≤S)))
        refine ⟨(final.1.answer,stopped final.2 checked (LiveCore.prepare_at_size o.graph o.capacity sz) ((T.boundary_call_bound pn pm).trans (by omega))
          (T.boundary_ops pn pm u sz) (fun _ => read) scan.paid (archive.card_le.trans (by omega))),?_⟩
        have record : ∃ x : LiveCore.FrozenInput T.graph T.capacity value,
            (inner T x).2=final.2 ∧ x.cut=(T.boundary pn pm).1 ∧ x.calls=final.1.boundaryCalls :=
          ⟨_,rfl,rfl,rfl⟩
        obtain ⟨input,ans,cut,calls⟩ := record
        refine ⟨T.graph,T.capacity,value,input,cap T,cheap T,dim,ans.symm,?_,?_,?_,?_⟩
        · change 0+archive.live.card≤4*0+0+3*0+0+input.cut.length
          rw [cut]
          simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] using T.archive_live_boundary pn pm archive u
        · change final.1.boundaryCalls≤ input.cut.length+1
          rw [←calls]
          exact input.call_bound
        · change 2*0+0+0+BridgeMassOrder.score T.graph T.capacity≤BridgeMassOrder.score o.graph o.capacity
          rw [BridgeMassOrder.compact_score]
          omega
        · rw [cut,T.boundary_eq]
          exact List.Nodup.filter _ (List.nodup_finRange _)
      | .next s =>
        have fall := s.drop
        let node := recur s.graph s.capacity s.queue s.archive s.unit s.even s.four value
          (attained pn pm (s.same.trans parent)) s.cache (fall.le.trans space) (s.mass.trans (mass.trans limit)) ((Nat.le_add_right _ _).trans (s.smaller.trans (scoreCeil.trans scoreRoom))) (by omega)
        let r := node.val
        let read := s.restore r.1
        let fees := restart r.2 fall s.length scan.paid read.paid
        refine ⟨(⟨read.paths,read.optimal⟩,s.ids ▸ fees),?_⟩
        obtain ⟨H,d,b,x,small,edgeBound,dim,payload,tries,calls,spent,unique⟩ := node.property
        have saved := s.retained
        have fall := s.smaller
        have moved : ∀ {old : Finset ℕ} (h : s.archive.ids=old), Retained finish S 0 archive (h ▸ fees) := by
          intro old h
          cases h
          refine ⟨H,d,b,x,small,edgeBound,dim,payload,?_,calls,?_,unique⟩
          · change r.2.batches+s.archive.live.card≤4*r.2.forks+r.2.tags+3*r.2.cleans+1+x.cut.length at tries
            change r.2.batches+archive.live.card≤4*r.2.forks+r.2.tags+3*(r.2.cleans+1)+0+x.cut.length
            omega
          · change 2*r.2.forks+r.2.tags+r.2.cleans+BridgeMassOrder.score H d≤BridgeMassOrder.score s.graph s.capacity at spent
            change 2*r.2.forks+r.2.tags+(r.2.cleans+1)+BridgeMassOrder.score H d≤BridgeMassOrder.score o.graph o.capacity
            omega
        exact moved s.ids
    let leaf : WarmBatchGrid.LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (BridgeMassOrder.score G c)
        (WarmBatchGrid.FourBound G c) (Receipt α True (Origin finish S) n m k S 0 0) :=
      fun o a z mass score four unit eu base cost stop why => (observed o a z mass score four unit eu base cost stop why).val
    let run := WarmBatchGrid.solveWithinScore hn hm hk S G c vs a leaf unit eu base cost cache room
    refine ⟨(⟨run.out.answer.val,run.out.answer.property,run.out.positive⟩,accumulate run),?_⟩
    let R := Receipt α True (Origin finish S) n m k S 0 0
    let claim {i j} (r : R i j) (live score : ℕ) := End finish S 0 live score r
    obtain ⟨live,score,found,visits,descent⟩ := WarmBatchGrid.solveWithinScore_actual hn hm hk S G c vs a leaf unit eu base cost cache room
      (@claim) (fun o arc z mass score shape u e val w stop why => (observed o arc z mass score shape u e val w stop why).property)
    obtain ⟨H,d,b,x,small,edgeBound,dim,out,tries,calls,rest,unique⟩ := found
    refine ⟨H,d,b,x,small,edgeBound,dim,out,?_,calls,?_,unique⟩
    · change run.batches+a.live.card≤4*run.out.forks+run.out.tags+1+live at visits
      change run.leafData.batches+live≤4*run.leafData.forks+run.leafData.tags+3*run.leafData.cleans+0+x.cut.length at tries
      change run.batches+run.leafData.batches+a.live.card≤4*(run.out.forks+run.leafData.forks)+(run.out.tags+run.leafData.tags)+3*run.leafData.cleans+1+x.cut.length
      omega
    · change 2*run.out.forks+run.out.tags+score≤BridgeMassOrder.score G c at descent
      change 2*run.leafData.forks+run.leafData.tags+run.leafData.cleans+BridgeMassOrder.score H d≤score at rest
      change 2*(run.out.forks+run.leafData.forks)+(run.out.tags+run.leafData.tags)+run.leafData.cleans+BridgeMassOrder.score H d≤BridgeMassOrder.score G c
      omega

/-- Run the mixed edit and cleanup phase with inherited pending vertices,
cached failed queries, and the scalar of its current physical graph. -/
def resume (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) α) :=
  let eu : InnerEuler G c := fun x h => by rw [normal.2 x h]; exact ⟨2,rfl⟩
  (drive hn hm hk S (ForkTagPotential.mass G c) G c finish (S+1) G c vs a normal.1 eu
    (fun x h => (normal.2 x h).le) base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)).val

theorem resume_actual (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m k (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) α)
    : End finish S 1 a.live.card (BridgeMassOrder.score G c)
      (resume hn hm hk S G c vs a normal base cost cache room finish).2 :=
  (drive hn hm hk S (ForkTagPotential.mass G c) G c finish (S+1) G c vs a normal.1
    (fun x h => by rw [normal.2 x h];exact ⟨2,rfl⟩) (fun x h => (normal.2 x h).le)
    base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)).property

end Multiflow.DoubleClique.Island.RankedWarm
