import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm

/-! Transport a charge on the selected frozen continuation through the warm
fork, tag, and cleanup loops. The reported rows and the observed scan order
are preserved. -/
namespace Multiflow.DoubleClique.Island.RoundedWarmBatchGrid
open GeneratorAssembly FrozenEdgeArchive FrozenBatchSelector FrozenBatchPhase ForkGridPhase
open PersistentForkLoop ForkValueScan ForkPhaseWork ForkTagPhases OptimizedPricing EdgePriceQuery
open WarmBatchGrid (FourBound LeafWithinRank LeafWithinScore)
open private F from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.drive
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmBatchGrid
variable {n m k : ℕ} {α : Type}

def Run.mapPayload {G : Network n m} {c : Fin G.nE→ℕ} {S pending stored : ℕ}
    (f : α→α) (r : Run G c k S pending stored (fun _ _ => α)) :
    Run G c k S pending stored (fun _ _ => α) :=
  { r with leafData := f r.leafData }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem advance_map (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ}
    {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop}
    (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
      BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf tagged : LeafWithinRank hn hm k limit maxMass within start (fun _ _ => α)) (f : α→α)
    (transport : ∀ o a l h i s u e b p z r,
      tagged o a l h i s u e b p z r = Prod.map id f (leaf o a l h i s u e b p z r)) (S fuel : ℕ)
    (recT : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm tagged S fuel) (recF : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm leaf S fuel)
    (ih : ∀ G c vs a u e b p z t s l h i sh, (recT G c vs a u e b p z t s l h i sh).val = ((recF G c vs a u e b p z t s l h i sh).val).mapPayload f) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀e,c e≤1) (e : InnerEuler G c) (b : ℕ)
      (p : values (F (by omega : 0<n) (by omega : 0<m)) G c=b)
      (z : Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs)
      (t : ForkTagPotential.size G c≤fuel+1) (s : ForkTagPotential.size G c≤S)
      (l : ForkTagPotential.size G c≤limit) (h : ForkTagPotential.mass G c≤maxMass)
      (i : within G c) (sh : start → FourBound G c),
      (Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance hn hm hk @down tagged S fuel recT G c vs a u e b p z t s l h i sh).val =
      ((Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance hn hm hk @down leaf S fuel recF G c vs a u e b p z t s l h i sh).val).mapPayload f := by
  have ht : tagged = fun o a l h i s u e b p z r => Prod.map id f (leaf o a l h i s u e b p z r) := by
    funext o a l h i s u e b p z r
    exact transport o a l h i s u e b p z r
  subst tagged
  let mapped : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm
      (fun o a l h i s u e b p z r => Prod.map id f (leaf o a l h i s u e b p z r)) S fuel :=
    fun G c vs a u e b p z t s l h i sh =>
      ⟨((recF G c vs a u e b p z t s l h i sh).val).mapPayload f,
        (ih G c vs a u e b p z t s l h i sh) ▸ (recT G c vs a u e b p z t s l h i sh).property⟩
  have eq : recT = mapped := by
    funext G c vs a u e b p z t s l h i sh
    exact Subtype.ext (ih G c vs a u e b p z t s l h i sh)
  intro G c vs a u e b p z t s l h i sh
  rw [eq]
  unfold Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved
  dsimp only [id_eq, mapped, Run.mapPayload, Prod.map]
  split
  · rfl
  · split <;> rfl

set_option maxRecDepth 8192 in
private theorem drive_map (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ}
    {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop}
    (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
      BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf tagged : LeafWithinRank hn hm k limit maxMass within start (fun _ _ => α)) (f : α→α)
    (transport : ∀ o a l h i s u e b p z r,
      tagged o a l h i s u e b p z r = Prod.map id f (leaf o a l h i s u e b p z r)) (S : ℕ) :
    ∀ (fuel : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀e,c e≤1) (e : InnerEuler G c) (b : ℕ)
      (p : values (F (by omega : 0<n) (by omega : 0<m)) G c=b)
      (z : Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs)
      (t : ForkTagPotential.size G c≤fuel) (s : ForkTagPotential.size G c≤S)
      (l : ForkTagPotential.size G c≤limit) (h : ForkTagPotential.mass G c≤maxMass)
      (i : within G c) (sh : start → FourBound G c),
      (Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.drive hn hm hk @down tagged S fuel G c vs a u e b p z t s l h i sh).val =
      ((Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.drive hn hm hk @down leaf S fuel G c vs a u e b p z t s l h i sh).val).mapPayload f := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs a u e b p z t
    unfold ForkTagPotential.size ForkPhaseSchedule.size at t
    omega
  | succ fuel ih =>
    exact advance_map hn hm hk @down leaf tagged f transport S fuel _ _ ih

/-- The fork and tag steps use the same scans, choose the same successors
and preserve all physical work of the phase when its leaf payload is mapped. -/
theorem solveWithinScore_map (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf tagged : LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c)
      (BridgeMassOrder.score G c) (FourBound G c) (fun _ _ => α))
    (f : α→α) (transport : ∀ o a l h i s u e b p z r,
      tagged o a l h i s u e b p z r = Prod.map id f (leaf o a l h i s u e b p z r))
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) :
    solveWithinScore hn hm hk S G c vs archive tagged unit eu base cost cache room =
      (solveWithinScore hn hm hk S G c vs archive leaf unit eu base cost cache room).mapPayload f :=
  drive_map (within:=fun H d => BridgeMassOrder.score H d≤BridgeMassOrder.score G c) hn hm hk (fun h a => h.trans a) leaf tagged f transport S S G c vs archive unit eu base _ cache room room le_rfl le_rfl le_rfl id

end Multiflow.DoubleClique.Island.RoundedWarmBatchGrid
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm

open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore BridgeMassOrder
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive_succ
  Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame
  Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
variable {n m k S bound roof : ℕ}

/-- A fee can inspect both the selected compact input and its frozen cut. -/
abbrev EndpointFee (n m : ℕ) :=
  (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) → FrozenInput H d base → ℕ

def FinishTransport (fee : EndpointFee n m) (real marked : RankedWarm.Finish n m k bound roof ℕ) : Prop :=
  ∀ H d b x mass rank, marked H d b x mass rank =
    let r := real H d b x mass rank
    (r.1,r.2+fee H d b x)

def FrozenSite.feeAt {root : Network n m} {caps : Fin root.nE→ℕ}
    (fee : EndpointFee n m) (e : FrozenSite n m S root caps) := fee e.graph e.cap e.base e.data

noncomputable def Charges.addEndpoint {root : Network n m} {caps : Fin root.nE→ℕ}
    (fee : EndpointFee n m) (x : Charges n m S root caps) : Charges n m S root caps :=
  let e := x.endpoint.out
  { x with ops := x.ops+e.feeAt fee, within := x.within.trans (Nat.le_add_right ..) }

private theorem Charges.same {root : Network n m} {caps : Fin root.nE→ℕ}
    {x y : Charges n m S root caps} (ops : x.ops=y.ops) (sites : x.sites=y.sites)
    (endpoint : x.endpoint=y.endpoint) : x=y := by
  cases x; cases y; simp_all

private theorem restore_add {root : Network n m} {caps : Fin root.nE→ℕ} (fee : EndpointFee n m)
    (before : ℕ) (child : Charges n m S root caps) (after : ℕ) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore before (child.addEndpoint fee) after =
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore before child after).addEndpoint fee := by
  refine Charges.same ?_ ?_ ?_
  · dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore, Charges.addEndpoint]
    omega
  · rfl
  · rfl

private theorem leaf_transport
    (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (real marked : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : EndpointFee n m) (transport : FinishTransport fee real marked)
    (f : ℕ) (recur tagged : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f)
    (ind : ∀ G c vs a u e four b p z s l h t, tagged G c vs a u e four b p z s l h t =
      Prod.map id (Charges.addEndpoint fee) (recur G c vs a u e four b p z s l h t))
    (G : Network n m) (c : Fin G.nE→ℕ) (four : WarmBatchGrid.FourBound G c)
    (room : ForkTagPotential.size G c≤S) (limit : ForkTagPotential.mass G c≤bound)
    (scoreRoom : score G c≤score root caps) (fuel : ForkTagPotential.size G c<f+1) :
    ∀ o a l h i s u e b p z r,
      Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound marked f tagged G c four room limit scoreRoom fuel o a l h i s u e b p z r =
      Prod.map id (Charges.addEndpoint fee)
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound real f recur G c four room limit scoreRoom fuel o a l h i s u e b p z r) := by
  have eqF : marked = fun H d b x mass rank =>
      ((real H d b x mass rank).1,(real H d b x mass rank).2+fee H d b x) := by
    funext H d b x mass rank
    exact transport H d b x mass rank
  have eqR : tagged = fun G c vs a u e four b p z s l h t =>
      Prod.map id (Charges.addEndpoint fee) (recur G c vs a u e four b p z s l h t) := by
    funext G c vs a u e four b p z s l h t
    exact ind G c vs a u e four b p z s l h t
  subst marked
  subst tagged
  intro o a l h i s u e b p z r
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt]
  split
  · refine Prod.ext ?_ ?_
    · rfl
    · dsimp only [Prod.map, id_eq, RoundedLiveCore.regularMeterObservedAt]
      refine Charges.same ?_ ?_ ?_
      · simp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal,
          Charges.addEndpoint, Erased.out_mk]
        dsimp only [FrozenSite.feeAt]
        omega
      · rfl
      · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · apply restore_add fee

private theorem phase_charge_add {root : Network n m} {caps : Fin root.nE→ℕ} {calls forks tags : ℕ}
    (survey : RoundedWarmBatchGrid.Survey n m S calls forks tags) (extra : ℕ)
    (child : Charges n m S root caps) (fee : EndpointFee n m) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase survey extra (child.addEndpoint fee) =
      (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase survey extra child).addEndpoint fee := by
  refine Charges.same ?_ rfl rfl
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase,Charges.addEndpoint]
  exact (Nat.add_assoc ..).symm

private theorem phase_add {root G : Network n m} {caps : Fin root.nE→ℕ} {c : Fin G.nE→ℕ}
    {pending stored : ℕ} (r : RoundedWarmBatchGrid.Run G c k S pending stored (fun _ _ => Charges n m S root caps))
    (fee : EndpointFee n m) :
    Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage (r.mapPayload (Charges.addEndpoint fee)) 0 =
      Prod.map id (Charges.addEndpoint fee) (Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage r 0) := by
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage,RoundedWarmBatchGrid.Run.mapPayload,Prod.map,id_eq]
  refine Prod.ext rfl ?_
  exact phase_charge_add r.survey _ r.leafData fee

attribute [local irreducible] Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage RoundedWarmBatchGrid.solveWithinScore
  RoundedWarmBatchGrid.Run.mapPayload Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt

set_option maxRecDepth 8192 in
private theorem step_transport (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (real marked : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : EndpointFee n m) (transport : FinishTransport fee real marked) (f : ℕ)
    (child tagged : Multiflow.DoubleClique.Island.RoundedRankedWarm.Continuation hn hm k S bound root caps f)
    (ih : ∀ G c vs a u e four b p z s l h t, tagged G c vs a u e four b p z s l h t =
      Prod.map id (Charges.addEndpoint fee) (child G c vs a u e four b p z s l h t)) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f+1),
      Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame hn hm hk S bound root caps rootBound marked f tagged G c vs a u e four b p z s l h t =
        Prod.map id (Charges.addEndpoint fee)
          (Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame hn hm hk S bound root caps rootBound real f child G c vs a u e four b p z s l h t) := by
  intro G c vs a u e four b p z s l h t
  let L := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound real f child G c four s l h t
  let M := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm hk S bound root caps rootBound marked f tagged G c four s l h t
  let run := RoundedWarmBatchGrid.solveWithinScore hn hm hk S G c vs a L u e b p z s
  have eq := RoundedWarmBatchGrid.solveWithinScore_map hn hm hk S G c vs a L M (Charges.addEndpoint fee)
    (leaf_transport hn hm hk S bound root caps rootBound real marked fee transport f child tagged ih G c four s l h t) u e b p z s
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame]
  exact (congrArg (fun x => Multiflow.DoubleClique.Island.RoundedRankedWarm.phasePackage x 0) eq).trans (phase_add run fee)

attribute [local irreducible] Multiflow.DoubleClique.Island.RoundedRankedWarm.advanceFrame
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive

set_option maxRecDepth 8192 in
private theorem drive_transport (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S bound : ℕ)
    (root : Network n m) (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (real marked : RankedWarm.Finish n m k bound (score root caps) ℕ)
    (fee : EndpointFee n m) (transport : FinishTransport fee real marked) :
    ∀ (f : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀j,c j≤1) (e : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (b : ℕ)
      (p : ∀ J,Optimal G c J → (b:ℝ)=2*value J)
      (z : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (s : ForkTagPotential.size G c≤S) (l : ForkTagPotential.mass G c≤bound)
      (h : score G c≤score root caps) (t : ForkTagPotential.size G c<f),
      Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound marked f G c vs a u e four b p z s l h t =
        Prod.map id (Charges.addEndpoint fee)
          (Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm hk S bound root caps rootBound real f G c vs a u e four b p z s l h t) := by
  intro f
  induction f with
  | zero => intro G c vs a u e four b p z s l h t; omega
  | succ f ih =>
    intro G c vs a u e four b p z s l h t
    rw [Multiflow.DoubleClique.Island.RoundedRankedWarm.drive_succ,
      Multiflow.DoubleClique.Island.RoundedRankedWarm.drive_succ]
    exact step_transport hn hm hk S bound root caps rootBound real marked fee transport f _ _ ih G c vs a u e four b p z s l h t

/-- Execute the warm recursion with an explicitly supplied frozen finisher. -/
def surveyedWith (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (finish : RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ) :
    UnitCleanup.Rows G c 2 × Charges n m S G c :=
  Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm (by decide) S (ForkTagPotential.mass G c) G c le_rfl
    finish (S+1) G c vs a normal.1 (fun x h => by rw [normal.2 x h]; exact ⟨2,rfl⟩)
    (fun x h => (normal.2 x h).le) base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)

/-- Replacing the actual frozen callback shifts precisely the terminal charge.
Rows, fork and selector observations, and the selected frozen endpoint agree. -/
theorem surveyed_transport (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c))
    (marked : RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ)
    (fee : EndpointFee n m)
    (transport : FinishTransport fee
      (MixedMeasuredFrame.Rounded.finish (by omega : 0<n) (by omega : 0<m) G c leaves) marked) :
    let real := surveyed hn hm S G c vs a normal base cost cache room leaves
    let out := surveyedWith hn hm S G c vs a normal base cost cache room marked
    let x := real.2.endpoint.out
    out.1=real.1 ∧ out.2.sites=real.2.sites ∧ out.2.endpoint=real.2.endpoint ∧
      out.2.ops=real.2.ops+fee x.graph x.cap x.base x.data := by
  have eq := drive_transport hn hm (by decide : 0<2) S (ForkTagPotential.mass G c) G c le_rfl _ marked fee transport
    (S+1) G c vs a normal.1 (fun x h => by rw [normal.2 x h]; exact ⟨2,rfl⟩) (fun x h => (normal.2 x h).le)
    base cost cache room le_rfl le_rfl (Nat.lt_succ_of_le room)
  dsimp only
  change surveyedWith hn hm S G c vs a normal base cost cache room marked = _ at eq
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Multiflow.DoubleClique.Island.RoundedRankedWarm
