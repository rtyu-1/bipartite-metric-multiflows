import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmInputs
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmBatchGrid
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore

/-! At a terminal warm phase, either a loop or a two-arm path can still
be removed, or a compact graph is ready for its connected-piece solver.
Each cleanup reduces the integer size. The returned charge includes the
operations of every warm phase and every subsequent restoration. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore
open private base_eq attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private sizes from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m k : ℕ}

structure FrozenSite (n m S : ℕ) (root : Network n m) (caps : Fin root.nE→ℕ) where
  graph : Network n m
  cap : Fin graph.nE → ℕ
  base : ℕ
  data : FrozenInput graph cap base
  space : 1+graph.nV+graph.nE≤S
  cheaper : BridgeMassOrder.score graph cap≤BridgeMassOrder.score root caps
  massRoom : ForkTagPotential.mass graph cap≤ForkTagPotential.mass root caps

/-- All fork and selector scans of a warm frame, including subsequent
cleanup phases. Only the ordinary counter survives compilation. -/
structure Charges (n m S : ℕ) (root : Network n m) (caps : Fin root.nE→ℕ) where
  ops : ℕ
  sites : Erased (List (RoundedWarmBatchGrid.Site n m S))
  endpoint : Erased (FrozenSite n m S root caps)
  within : (sites.out.map (fun x => x.scan.ops)).sum +
    (sites.out.map RoundedWarmBatchGrid.Site.selection).sum ≤ ops

private def Charges.terminal {S : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ} (cost : ℕ) (endSite : Erased (FrozenSite n m S root caps)) :
    Charges n m S root caps := ⟨cost,Erased.mk [],endSite,by simp⟩

private def Charges.restore {S : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ} (before : ℕ) (child : Charges n m S root caps) (after : ℕ) :
    Charges n m S root caps :=
  ⟨before+child.ops+after,child.sites,child.endpoint,child.within.trans (by omega)⟩

private def Charges.phase {S calls forks selectors : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ}
    (here : RoundedWarmBatchGrid.Survey n m S calls forks selectors) (extra : ℕ)
    (later : Charges n m S root caps) : Charges n m S root caps := by
  refine ⟨forks+selectors+extra+later.ops, Erased.mk (here.sites.out ++ later.sites.out), later.endpoint, ?_⟩
  simp only [Erased.out_mk,List.map_append,List.sum_append,here.forks_eq,here.selector_eq]
  have := later.within
  omega

private abbrev Continuation (hn : 2≤n) (hm : 2≤m) (k S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (fuel : ℕ) :=
    (G : Network n m) → (c : Fin G.nE→ℕ) → (vs : List (Fin G.nV)) → (a : Archive G c) →
    (∀ e,c e≤1) → InnerEuler G c → WarmBatchGrid.FourBound G c → (base : ℕ) →
    (∀ J,Optimal G c J → (base:ℝ)=2*value J) → Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs →
    ForkTagPotential.size G c≤S → ForkTagPotential.mass G c≤bound → BridgeMassOrder.score G c≤BridgeMassOrder.score root caps →
    ForkTagPotential.size G c<fuel → UnitCleanup.Rows G c k × Charges n m S root caps

/-- The callback selected by one warm batch. Cleanup resumes the supplied
smaller-fuel continuation; a ready compact graph calls the installed finish. -/
private def leafAt (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ)
    (f : ℕ) (recur : Continuation hn hm k S bound root caps f) (G : Network n m) (c : Fin G.nE→ℕ)
    (four : WarmBatchGrid.FourBound G c) (room : ForkTagPotential.size G c≤S)
    (limit : ForkTagPotential.mass G c≤bound) (scoreRoom : BridgeMassOrder.score G c≤BridgeMassOrder.score root caps)
    (fuel : ForkTagPotential.size G c<f+1) :
    WarmBatchGrid.LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c)
        (BridgeMassOrder.score G c) (WarmBatchGrid.FourBound G c) (fun _ _ => Charges n m S root caps) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let W := PureTagResume.prices pn pm
  exact fun o archive ceiling mass scoreCeil shape u e value witness closed frozen => by
    have space := ceiling.trans room
    have parent : W o.graph o.capacity=value := base_eq pn pm witness
    have empty : Cached W o.graph o.capacity [] := fun x _ Q => parent ▸ closed x Q
    let scan := WarmCleanup.inspect pn pm hk S o.graph o.capacity archive u e (shape four) empty space
    match scan.result with
    | .ready normalized free =>
      have cap (U : LiveCore.View o.graph o.capacity) : ForkTagPotential.mass U.graph U.capacity≤bound :=
        (CleanupMass.compact_mass U).le.trans (mass.trans limit)
      have cheap (U : LiveCore.View o.graph o.capacity) : BridgeMassOrder.score U.graph U.capacity≤BridgeMassOrder.score root caps :=
        (BridgeMassOrder.compact_score o.capacity U).le.trans (scoreCeil.trans scoreRoom)
      let final := RoundedLiveCore.regularMeterObservedAt hn hm o u e value witness closed frozen normalized free
        (fun T x =>
          let y := finish T.graph T.capacity value x (cap T) (cheap T)
          have small : 1+T.graph.nV+T.graph.nE≤S := by
            obtain ⟨v,j⟩ := sizes T
            unfold ForkTagPotential.size ForkPhaseSchedule.size at space
            omega
          let endSite : FrozenSite n m S root caps :=
            ⟨T.graph,T.capacity,value,x,small,cheap T,(cap T).trans rootBound⟩
          (⟨y.1.paths,y.1.optimal⟩,(y.2,Erased.mk endSite)))
      exact (final.1.answer,Charges.terminal (scan.ops+final.1.setupOps+final.1.boundaryOps+final.1.readOps+final.2.1) final.2.2)
    | .next s =>
      have fall := s.drop
      have lowerSize := ceiling.trans_lt fuel
      let child := recur s.graph s.capacity s.queue s.archive s.unit s.even s.four value
        (attained pn pm (s.same.trans parent)) s.cache (fall.le.trans space) (s.mass.trans (mass.trans limit))
        ((Nat.le_add_right _ _).trans (s.smaller.trans (scoreCeil.trans scoreRoom))) (by omega)
      let read := s.restore child.1
      exact (⟨read.paths,read.optimal⟩,Charges.restore scan.ops child.2 read.ops)

private def phasePackage {root G : Network n m} {caps : Fin root.nE→ℕ} {c : Fin G.nE→ℕ}
    {S pending stored : ℕ} (r : RoundedWarmBatchGrid.Run G c k S pending stored (fun _ _ => Charges n m S root caps))
    (meter : ℕ) :=
  ((⟨r.out.answer.val,r.out.answer.property,r.out.positive⟩ : UnitCleanup.Rows G c k),
    Charges.phase r.survey
      (r.out.forkReadOps+r.out.tagReadOps+(r.out.forks+r.out.tags+1)*(256*(S+20)^2)+meter) r.leafData)

private def advanceFrame (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) (f : ℕ)
    (recur : Continuation hn hm k S bound root caps f) : Continuation hn hm k S bound root caps (f+1) := by
    intro G c vs a unit eu four base cost cache room limit scoreRoom fuel
    let leaf := leafAt hn hm hk S bound root caps rootBound finish f recur G c four room limit scoreRoom fuel
    let r := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a leaf unit eu base cost cache room
    exact phasePackage r 0

private def drive (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) :
    (fuel : ℕ) → Continuation hn hm k S bound root caps fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs a unit eu four base cost cache room limit scoreRoom impossible
    exact False.elim (by omega)
  | succ f recur => exact advanceFrame hn hm hk S bound root caps rootBound finish f recur

private theorem drive_succ (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) (f : ℕ) :
    drive hn hm hk S bound root caps rootBound finish (f+1) = advanceFrame hn hm hk S bound root caps rootBound finish f (drive hn hm hk S bound root caps rootBound finish f) := rfl

/-- Resume on the inherited queue of this root or bridge child. -/
def surveyed (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (BridgeMassOrder.score G c)) :
    UnitCleanup.Rows G c 2 × Charges n m S G c :=
  drive hn hm (by decide) S (ForkTagPotential.mass G c) G c le_rfl
    (MixedMeasuredFrame.Rounded.finish (by omega) (by omega) G c leaves) (S+1) G c vs a normal.1
    (fun x h => by rw [normal.2 x h];exact ⟨2,rfl⟩) (fun x h => (normal.2 x h).le)
    base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)

def run (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (BridgeMassOrder.score G c)) :
    Work (UnitCleanup.Rows G c 2) :=
  let out := surveyed hn hm S G c vs a normal base cost cache room leaves
  ⟨out.1,out.2.ops⟩

end Multiflow.DoubleClique.Island.RoundedRankedWarm
