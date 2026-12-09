import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmFeeProgram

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
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive_succ
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.same from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmTransport
open private Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPhaseFees

open private Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedAdvance
  Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive_succ
  Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit
  Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit_eq
  Multiflow.DoubleClique.Island.RoundedRankedWarm.boundaryDebit
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans
  Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf
  Multiflow.DoubleClique.Island.RoundedRankedWarm.leaf_fee from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmFeeProgram

private theorem phase_bill {root : Network n m} {caps : Fin root.nE→ℕ} {S calls forks sels : ℕ}
    (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) (here : RoundedWarmBatchGrid.Survey n m S calls forks sels)
    (extra : ℕ) (child : Charges n m S root caps) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase {here with meter := (here.sites.out.map (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)).sum}
      (extra+(here.sites.out.map (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)).sum)
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee child) =
      Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase here (extra+0) child) := by
  refine Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.same ?_ rfl rfl
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase,Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans]
  simp only [Erased.out_mk,List.map_append,List.sum_append]
  omega

private theorem phasePackage_fee {root G : Network n m} {caps : Fin root.nE→ℕ} {c : Fin G.nE→ℕ}
    {S pending stored : ℕ} (hn : 0<n) (hm : 0<m) (fee : LabelFee n m)
    (r : RoundedWarmBatchGrid.Run G c k S pending stored (fun _ _ => Charges n m S root caps)) :
    let out := Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)
      (r.mapPayload (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee))
    phasePackage out out.survey.meter = Prod.map id (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee) (phasePackage r 0) := by
  dsimp only [phasePackage,Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter,
    RoundedWarmBatchGrid.Run.mapPayload,Prod.map,id_eq]
  refine Prod.ext rfl ?_
  dsimp only
  exact phase_bill hn hm fee r.survey
    (r.out.forkReadOps+r.out.tagReadOps+(r.out.forks+r.out.tags+1)*(256*(S+20)^2)) r.leafData

private theorem phase_transport {root G : Network n m} {caps : Fin root.nE→ℕ} {c : Fin G.nE→ℕ}
    {S pending stored : ℕ} (hn : 0<n) (hm : 0<m) (fee : LabelFee n m)
    (original observed : RoundedWarmBatchGrid.Run G c k S pending stored (fun _ _ => Charges n m S root caps))
    (same : observed=Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)
        (original.mapPayload (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee))) :
    phasePackage observed observed.survey.meter =
      Prod.map id (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans hn hm fee)
        (phasePackage original 0) := by
  subst observed
  exact phasePackage_fee hn hm fee original

section

attribute [local irreducible] phasePackage RoundedWarmBatchGrid.solveWithinScore RoundedWarmBatchGrid.observedWithinScore
  Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt
  Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter RoundedWarmBatchGrid.Run.mapPayload

set_option maxRecDepth 8192 in
private theorem step_fee (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : LabelFee n m) (f : ℕ)
    (child charged : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f)
    (agreement : ∀ G c vs a u e four b p z s l h t, charged G c vs a u e four b p z s l h t =
      Prod.map id (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans (by omega : 0<n) (by omega : 0<m) fee)
        (child G c vs a u e four b p z s l h t)) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      let plain := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound finish f child G c four s l h t
      let marked := Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf fee hn hm hk S bound root caps rootBound finish f charged G c four s l h t
      let run := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a plain u e b p z s
      let bill := Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans (S:=S) (root:=root) (caps:=caps) (by omega : 0<n) (by omega : 0<m) fee
      let obs := RoundedWarmBatchGrid.observedWithinScore hn hm hk S (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) G c vs a marked u e b p z s
      phasePackage obs obs.survey.meter = Prod.map id bill (phasePackage run 0) := by
    intro G c vs a u e four b p z s l h t
    let plain := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound finish f child G c four s l h t
    let marked := Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf fee hn hm hk S bound root caps rootBound finish f charged G c four s l h t
    let run := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a plain u e b p z s
    let bill := Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans (S:=S) (root:=root) (caps:=caps) (by omega : 0<n) (by omega : 0<m) fee
    let obs := RoundedWarmBatchGrid.observedWithinScore hn hm hk S (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) G c vs a marked u e b p z s
    have eq := RoundedWarmBatchGrid.solveWithinScore_map hn hm hk S G c vs a plain marked bill
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.leaf_fee hn hm hk S bound root caps rootBound finish fee f child charged agreement G c four s l h t) u e b p z s
    have observed := RoundedWarmBatchGrid.observedWithinScore_eq hn hm hk S (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) G c vs a marked u e b p z s
    change phasePackage obs obs.survey.meter = Prod.map id bill (phasePackage run 0)
    have motion : obs=Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) (run.mapPayload bill) :=
      observed.trans (congrArg (Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Run.setMeter
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)) eq)
    exact phase_transport (by omega : 0<n) (by omega : 0<m) fee run obs motion

private theorem plain_package (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (f : ℕ) (child : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      let plain := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound finish f child G c four s l h t
      let run := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a plain u e b p z s
      Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame hn hm hk S bound root caps rootBound finish f child G c vs a u e four b p z s l h t = phasePackage run 0 := by
  intro G c vs a u e four b p z s l h t
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame]

private theorem plain_step (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (f : ℕ) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      let child := Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound finish f
      let plain := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound finish f child G c four s l h t
      let run := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a plain u e b p z s
      Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound finish (f+1) G c vs a u e four b p z s l h t = phasePackage run 0 := by
  intro G c vs a u e four b p z s l h t
  rw [Multiflow.DoubleClique.Island.RoundedRankedWarm.drive_succ]
  exact plain_package hn hm hk S bound root caps rootBound finish f (Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound finish f) G c vs a u e four b p z s l h t

private theorem metered_package (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : LabelFee n m) (f : ℕ) (charged : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      let marked := Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf fee hn hm hk S bound root caps rootBound finish f charged G c four s l h t
      let obs := RoundedWarmBatchGrid.observedWithinScore hn hm hk S (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) G c vs a marked u e b p z s
      Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedAdvance fee hn hm hk S bound root caps rootBound finish f charged G c vs a u e four b p z s l h t = phasePackage obs obs.survey.meter := by
  intro G c vs a u e four b p z s l h t
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedAdvance]

private theorem metered_step (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : LabelFee n m) (f : ℕ) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      let charged := Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive fee hn hm hk S bound root caps rootBound finish f
      let marked := Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedLeaf fee hn hm hk S bound root caps rootBound finish f charged G c four s l h t
      let obs := RoundedWarmBatchGrid.observedWithinScore hn hm hk S (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee) G c vs a marked u e b p z s
      Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive fee hn hm hk S bound root caps rootBound finish (f+1) G c vs a u e four b p z s l h t = phasePackage obs obs.survey.meter := by
  intro G c vs a u e four b p z s l h t
  rw [Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive_succ]
  exact metered_package hn hm hk S bound root caps rootBound finish fee f (Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive fee hn hm hk S bound root caps rootBound finish f) G c vs a u e four b p z s l h t

set_option maxRecDepth 8192 in
private theorem drive_fee (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : LabelFee n m) :
    ∀ (f : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f),
      Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive fee hn hm hk S bound root caps rootBound finish f G c vs a u e four b p z s l h t =
        Prod.map id (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans (by omega : 0<n) (by omega : 0<m) fee)
          (Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound finish f G c vs a u e four b p z s l h t) := by
  intro f
  induction f with
  | zero => intro G c vs a u e four b p z s l h t; omega
  | succ f ih =>
    intro G c vs a u e four b p z s l h t
    have real := plain_step hn hm hk S bound root caps rootBound finish f G c vs a u e four b p z s l h t
    have tagged := metered_step hn hm hk S bound root caps rootBound finish fee f G c vs a u e four b p z s l h t
    have step := step_fee hn hm hk S bound root caps rootBound finish fee f
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound finish f)
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.pricedDrive fee hn hm hk S bound root caps rootBound finish f)
      ih G c vs a u e four b p z s l h t
    dsimp only at real tagged step
    exact tagged.trans (step.trans (congrArg (Prod.map id
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans (by omega : 0<n) (by omega : 0<m) fee)) real.symm))

end

private theorem site_total {S : ℕ} (fee : LabelFee n m) (xs : List (RoundedWarmBatchGrid.Site n m S)) :
    (xs.map (Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit fee)).sum=((xs.flatMap queries).map (fun q => fee q.1 q.2)).sum := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Multiflow.DoubleClique.Island.RoundedRankedWarm.siteDebit_eq,ih]

theorem pricedSurveyed_fee (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (finish : RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ) (fee : LabelFee n m) :
    let r := surveyedWith hn hm S G c vs a normal base cost cache room finish
    let out := pricedSurveyed hn hm S G c vs a normal base cost cache room finish fee
    let x := r.2.endpoint.out
    out.1=r.1 ∧ out.2.sites=r.2.sites ∧ out.2.endpoint=r.2.endpoint ∧
      out.2.ops=r.2.ops+((r.2.sites.out.flatMap queries).map (fun q => fee q.1 q.2)).sum +
        ((RoundedLiveCore.endSets (by omega : 0<n) (by omega : 0<m) x.graph x.cap).map
          (fun U => fee x.graph (BatchPriceQuery.probe x.cap U))).sum := by
  have eq := drive_fee hn hm (by decide : 0<2) S (ForkTagPotential.mass G c) G c le_rfl finish fee
    (S+1) G c vs a normal.1 (fun x h => by rw [normal.2 x h]; exact ⟨2,rfl⟩) (fun x h => (normal.2 x h).le)
    base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)
  dsimp only
  let r := surveyedWith hn hm S G c vs a normal base cost cache room finish
  change pricedSurveyed hn hm S G c vs a normal base cost cache room finish fee =
    Prod.map id (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans
      (by omega : 0<n) (by omega : 0<m) fee) r at eq
  rw [eq]
  dsimp only [Prod.map,id_eq,Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.addScans,
    Multiflow.DoubleClique.Island.RoundedRankedWarm.boundaryDebit]
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [site_total]

end Multiflow.DoubleClique.Island.RoundedRankedWarm
