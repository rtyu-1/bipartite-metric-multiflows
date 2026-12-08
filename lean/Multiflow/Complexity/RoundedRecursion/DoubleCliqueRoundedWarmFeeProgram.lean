import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmTransport
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmScanFees
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPhaseFees
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedBoundaryVisits

/-! Fees on the actual warm frame, including cleanup restarts and the final compact boundary. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore
open private base_eq attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private sizes from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m k : ℕ}

open ScopedFrozenBins.Rounded (LabelFee)
open BridgeMassOrder (score)
open private phasePackage from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.same from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmTransport
open private Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPhaseFees

private def pricedLeaf (fee : LabelFee n m) (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ)
    (f : ℕ) (recur : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f) (G : Network n m) (c : Fin G.nE→ℕ)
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
          (⟨y.1.paths,y.1.optimal⟩,(y.2,Erased.mk endSite))) fee
      exact (final.1.answer,Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal (scan.ops+final.1.setupOps+final.1.boundaryOps+final.1.readOps+final.2.1) final.2.2)
    | .next s =>
      have fall := s.drop
      have lowerSize := ceiling.trans_lt fuel
      let child := recur s.graph s.capacity s.queue s.archive s.unit s.even s.four value
        (attained pn pm (s.same.trans parent)) s.cache (fall.le.trans space) (s.mass.trans (mass.trans limit))
        ((Nat.le_add_right _ _).trans (s.smaller.trans (scoreCeil.trans scoreRoom))) (by omega)
      let read := s.restore child.1
      exact (⟨read.paths,read.optimal⟩,Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore scan.ops child.2 read.ops)

private def siteDebit {S : ℕ} (fee : LabelFee n m) (x : RoundedWarmBatchGrid.Site n m S) :=
  pricedSite x fee - (x.scan.ops+x.selection)

private theorem siteDebit_eq {S : ℕ} (fee : LabelFee n m) (x : RoundedWarmBatchGrid.Site n m S) :
    siteDebit fee x=((queries x).map (fun q => fee q.1 q.2)).sum := by
  rw [siteDebit,pricedSite_fee,Nat.add_sub_cancel_left]

private def boundaryDebit (hn : 0<n) (hm : 0<m) (fee : LabelFee n m)
    (H : Network n m) (c : Fin H.nE→ℕ) :=
  ((RoundedLiveCore.endSets hn hm H c).map (fun U => fee H (BatchPriceQuery.probe c U))).sum

private noncomputable def Charges.addScans {S : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ}
    (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) (x : Charges n m S root caps) : Charges n m S root caps :=
  {x with ops := x.ops + (x.sites.out.map (siteDebit fee)).sum +
    boundaryDebit hn hm fee x.endpoint.out.graph x.endpoint.out.cap, within := x.within.trans (by omega)}

private def pricedAdvance (fee : LabelFee n m) (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) (f : ℕ)
    (recur : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f) : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps (f+1) := by
    intro G c vs a unit eu four base cost cache room limit scoreRoom fuel
    let leaf := pricedLeaf fee hn hm hk S bound root caps rootBound finish f recur G c four room limit scoreRoom fuel
    let r := RoundedWarmBatchGrid.observedWithinScore hn hm hk S (siteDebit fee) G c vs a leaf unit eu base cost cache room
    exact phasePackage r r.survey.meter

private def pricedDrive (fee : LabelFee n m) (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) :
    (fuel : ℕ) → Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs a unit eu four base cost cache room limit scoreRoom impossible
    exact False.elim (by omega)
  | succ f recur => exact pricedAdvance fee hn hm hk S bound root caps rootBound finish f recur

private theorem pricedDrive_succ (fee : LabelFee n m) (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m k bound (BridgeMassOrder.score root caps) ℕ) (f : ℕ) :
    pricedDrive fee hn hm hk S bound root caps rootBound finish (f+1) = pricedAdvance fee hn hm hk S bound root caps rootBound finish f (pricedDrive fee hn hm hk S bound root caps rootBound finish f) := rfl

/-- Execute each phase with its installed scalar observer and propagate the fee
through cleanup to the final boundary and supplied frozen continuation. -/
def pricedSurveyed (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (finish : RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ) (fee : LabelFee n m) :
    UnitCleanup.Rows G c 2 × Charges n m S G c :=
  pricedDrive fee hn hm (by decide) S (ForkTagPotential.mass G c) G c le_rfl
    finish (S+1) G c vs a normal.1 (fun x h => by rw [normal.2 x h]; exact ⟨2,rfl⟩)
    (fun x h => (normal.2 x h).le) base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)

private theorem restore_add {S : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ} (hn : 0<n) (hm : 0<m) (fee : LabelFee n m)
    (before : ℕ) (child : Charges n m S root caps) (after : ℕ) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore before (child.addScans hn hm fee) after =
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore before child after).addScans hn hm fee := by
  refine Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.same ?_ ?_ ?_
  · dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore, Charges.addScans]
    omega
  · rfl
  · rfl

private theorem terminal_fee {S : ℕ} {root : Network n m} {caps : Fin root.nE→ℕ}
    (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) (endSite : Erased (FrozenSite n m S root caps))
    (scan setup boundary read finish extra : ℕ)
    (cost : extra=boundaryDebit hn hm fee endSite.out.graph endSite.out.cap) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
      (scan+setup+(boundary+extra)+read+finish) endSite =
    (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
      (scan+setup+boundary+read+finish) endSite).addScans hn hm fee := by
  refine Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.same ?_ rfl rfl
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal,Charges.addScans]
  simp only [Erased.out_mk,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

private theorem leaf_fee
    (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : LabelFee n m)
    (f : ℕ) (recur tagged : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f)
    (ind : ∀ G c vs a u e four b p z s l h t, tagged G c vs a u e four b p z s l h t =
      Prod.map id (Charges.addScans (by omega : 0<n) (by omega : 0<m) fee) (recur G c vs a u e four b p z s l h t))
    (G : Network n m) (c : Fin G.nE→ℕ) (four : WarmBatchGrid.FourBound G c)
    (room : ForkTagPotential.size G c≤S) (limit : ForkTagPotential.mass G c≤bound)
    (scoreRoom : score G c≤score root caps) (fuel : ForkTagPotential.size G c<f+1) :
    ∀ o a l h i s u e b p z r,
      pricedLeaf fee hn hm hk S bound root caps rootBound finish f tagged G c four room limit scoreRoom fuel o a l h i s u e b p z r =
      Prod.map id (Charges.addScans (by omega : 0<n) (by omega : 0<m) fee)
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound finish f recur G c four room limit scoreRoom fuel o a l h i s u e b p z r) := by
  have eqR : tagged = fun G c vs a u e four b p z s l h t =>
      Prod.map id (Charges.addScans (by omega : 0<n) (by omega : 0<m) fee) (recur G c vs a u e four b p z s l h t) := by
    funext G c vs a u e four b p z s l h t
    exact ind G c vs a u e four b p z s l h t
  subst tagged
  intro o a l h i s u e b p z r
  dsimp only [pricedLeaf,Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt]
  split
  · rename_i normalized free hit
    simp only [hit]
    rw [RoundedLiveCore.regular_fee]
    refine Prod.ext rfl ?_
    dsimp only [Prod.map,id_eq]
    apply terminal_fee (by omega : 0<n) (by omega : 0<m) fee
    dsimp only [RoundedLiveCore.regularMeterObservedAt]
    have erased (x : FrozenSite n m S root caps) :
        boundaryDebit (by omega : 0<n) (by omega : 0<m) fee (Erased.mk x).out.graph (Erased.mk x).out.cap =
          boundaryDebit (by omega : 0<n) (by omega : 0<m) fee x.graph x.cap :=
      congrArg (fun y : FrozenSite n m S root caps => boundaryDebit (by omega) (by omega) fee y.graph y.cap)
        (Erased.out_mk x)
    rw [erased]
    rfl
  · rename_i step hit
    simp only [hit]
    refine Prod.ext rfl ?_
    apply restore_add (by omega : 0<n) (by omega : 0<m) fee


end Multiflow.DoubleClique.Island.RoundedRankedWarm
