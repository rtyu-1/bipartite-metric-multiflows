import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPaymentBounds

/-! The price for a warm frame follows the actual queue and the cleanup
recursion. The active entries of the archive carry the selector credit
from one phase to the next. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm

open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore BridgeMassOrder
open private attained base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private Continuation phasePackage advanceFrame drive_succ from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
variable {n m S bound roof : ℕ}

open private Paid phase_paid cleanup_paid ready_paid from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPaymentBounds

private theorem phase_balance {fee child live last rank parent q current cut price tail : ℕ}
    (phase : fee+(live+13+16*parent)*price ≤ (3*q+16+16*current+last)*price)
    (leaf : child+(last+16*rank)*price ≤ tail+(13+16*parent+16*cut)*price) :
    (fee+child)+(live+16*rank)*price ≤ tail+(3*q+16+16*current+16*cut)*price := by
  simp only [Nat.add_mul] at phase leaf ⊢
  omega

private theorem phase_ops {root : Network n m} {caps : Fin root.nE→ℕ} {calls forks selectors : ℕ}
    (survey : RoundedWarmBatchGrid.Survey n m S calls forks selectors) (extra : ℕ)
    (later : Charges n m S root caps) :
    (Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase survey extra later).ops =
      forks+selectors+extra+later.ops := by
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase]

attribute [local irreducible] Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase

private theorem phasePackage_ops {root G : Network n m} {caps : Fin root.nE→ℕ} {c : Fin G.nE→ℕ}
    {q stored : ℕ} (r : RoundedWarmBatchGrid.Run G c 2 S q stored (fun _ _ => Charges n m S root caps)) :
    (phasePackage r 0).2.ops = r.out.forkOps+r.out.selectorOps+
      (r.out.forkReadOps+r.out.tagReadOps+(r.out.forks+r.out.tags+1)*(256*(S+20)^2))+r.leafData.ops := by
  dsimp only [phasePackage]
  rw [phase_ops, Nat.add_zero]

attribute [local irreducible] Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  RoundedWarmBatchGrid.solveWithinScore phasePackage RoundedLiveCore.regularMeterObservedAt

private def ContinuationPaid (hn : 2≤n) (hm : 2≤m) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (finish : RankedWarm.Finish n m 2 bound (score root caps) ℕ)
    (fuel : ℕ) (recur : Continuation hn hm 2 S bound root caps fuel) : Prop :=
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (base : ℕ)
      (cost : ∀ J,Optimal G c J → (base:ℝ)=2*Multiflow.DoubleClique.value J)
      (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (room : ForkTagPotential.size G c≤S) (limit : ForkTagPotential.mass G c≤bound)
      (scoreRoom : score G c≤score root caps) (short : ForkTagPotential.size G c<fuel),
      Paid finish S (3*vs.length+16) a.live.card (score G c)
        (recur G c vs a unit eu four base cost cache room limit scoreRoom short).2.ops

set_option maxRecDepth 4096 in
private theorem leaf_paid (hn : 2≤n) (hm : 2≤m) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m 2 bound (score root caps) ℕ)
    (f : ℕ) (recurse : Continuation hn hm 2 S bound root caps f)
    (ih : ContinuationPaid hn hm S bound root caps finish f recurse)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : WarmBatchGrid.FourBound G c) (room : ForkTagPotential.size G c≤S)
    (limit : ForkTagPotential.mass G c≤bound) (scoreRoom : score G c≤score root caps)
    (fuel : ForkTagPotential.size G c<f+1) :
    let leaf := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm (by decide : 0<2)
      S bound root caps rootBound finish f recurse G c four room limit scoreRoom fuel
    ∀ (o : Output n m) (archive : Archive o.graph o.capacity) ceiling mass scoreCeil shape u e value witness closed frozen,
        Paid finish S 13 archive.live.card (score o.graph o.capacity) (leaf o archive ceiling mass scoreCeil shape u e value witness closed frozen).2.ops := by
  dsimp only
  intro o archive ceiling mass scoreCeil shape u e value witness closed frozen
  let space := ceiling.trans room
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let W := PureTagResume.prices pn pm
  have parent : W o.graph o.capacity=value := base_eq pn pm witness
  have empty : Cached W o.graph o.capacity [] := fun x _ Q => parent ▸ closed x Q
  let scan := WarmCleanup.inspect pn pm (by decide : 0<2) S o.graph o.capacity archive u e (shape four) empty space
  dsimp only [Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt]
  split
  · rename_i norm free eq
    have cap (T : LiveCore.View o.graph o.capacity) : ForkTagPotential.mass T.graph T.capacity≤bound :=
      (CleanupMass.compact_mass T).le.trans (mass.trans limit)
    have cheap (T : LiveCore.View o.graph o.capacity) : score T.graph T.capacity≤score root caps :=
      (compact_score o.capacity T).le.trans (scoreCeil.trans scoreRoom)
    exact ready_paid hn hm finish o archive space u e value witness closed frozen norm free cap cheap _ scan.ops scan.paid
  · rename_i step eq
    apply cleanup_paid finish space step scan.ops _ _ scan.paid
    · exact (step.restore _).paid
    · apply ih

set_option maxRecDepth 4096 in
private theorem step_paid (hn : 2≤n) (hm : 2≤m) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps)
    (finish : RankedWarm.Finish n m 2 bound (score root caps) ℕ)
    (f : ℕ) (recurse : Continuation hn hm 2 S bound root caps f)
    (ih : ContinuationPaid hn hm S bound root caps finish f recurse) :
    ContinuationPaid hn hm S bound root caps finish (f+1)
      (advanceFrame hn hm (by decide : 0<2) S bound root caps rootBound finish f recurse) := by
  intro G c vs a unit eu four base cost cache room limit scoreRoom fuel
  let leaf := Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt hn hm (by decide : 0<2)
    S bound root caps rootBound finish f recurse G c four room limit scoreRoom fuel
  let r := RoundedWarmBatchGrid.solveWithinScore hn hm (by decide : 0<2) S G c vs a leaf unit eu base cost cache room
  let claim {i j : ℕ} (bill : (fun _ _ : ℕ => Charges n m S root caps) i j) (live rank : ℕ) :=
    Paid finish S 13 live rank bill.ops
  have ok := leaf_paid hn hm S bound root caps rootBound finish f recurse ih G c four room limit scoreRoom fuel
  obtain ⟨live,parent,close,inventory,drop⟩ := RoundedWarmBatchGrid.solveWithinScore_actual hn hm
    (by decide : 0<2) S G c vs a leaf unit eu base cost cache room (@claim) ok
  obtain ⟨H,d,b,x,mass,cap,dim,unique,rank,pay⟩ := close
  refine ⟨H,d,b,x,mass,cap,dim,unique,by omega,?_⟩
  let p := unitPrice n m S
  let edit := (r.out.forks+r.out.tags+1)*(256*(S+20)^2)
  let fee := r.out.forkOps+r.out.selectorOps+(r.out.forkReadOps+r.out.tagReadOps+edit)
  have round := phase_paid room r inventory drop
  change fee+(a.live.card+13+16*parent)*p≤(3*vs.length+16+16*score G c+live)*p at round
  change r.leafData.ops+(live+16*score H d)*p≤(finish H d b x mass cap).2+(13+16*parent+16*x.cut.length)*p at pay
  change (phasePackage r 0).2.ops+_≤_
  rw [phasePackage_ops]
  change (fee+r.leafData.ops)+(a.live.card+16*score H d)*p ≤
    (finish H d b x mass cap).2+(3*vs.length+16+16*score G c+16*x.cut.length)*p
  exact phase_balance round pay


set_option maxRecDepth 4096 in
private theorem driver_paid (hn : 2≤n) (hm : 2≤m) (S bound : ℕ) (root : Network n m)
    (caps : Fin root.nE→ℕ) (rootBound : bound≤ForkTagPotential.mass root caps) (finish : RankedWarm.Finish n m 2 bound (score root caps) ℕ) :
    ∀ (fuel : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (four : WarmBatchGrid.FourBound G c) (base : ℕ)
      (cost : ∀ J,Optimal G c J → (base:ℝ)=2*Multiflow.DoubleClique.value J)
      (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
      (room : ForkTagPotential.size G c≤S) (limit : ForkTagPotential.mass G c≤bound)
      (scoreRoom : score G c≤score root caps) (short : ForkTagPotential.size G c<fuel),
      Paid finish S (3*vs.length+16) a.live.card (score G c)
        (Multiflow.DoubleClique.Island.RoundedRankedWarm.drive hn hm (by decide : 0<2) S bound root caps rootBound finish fuel G c vs a unit eu four base cost cache room limit scoreRoom short).2.ops := by
  intro f
  change ContinuationPaid hn hm S bound root caps finish f _
  induction f with
  | zero => intro G c vs a unit eu four base cost cache room limit scoreRoom short; omega
  | succ f ih =>
    rw [drive_succ]
    exact step_paid hn hm S bound root caps rootBound finish f _ ih

private theorem run_balance {ops live rank current cut q price tail : ℕ} (order : rank ≤ current)
    (paid : ops+(live+16*rank)*price ≤ tail+(3*q+16+16*current+16*cut)*price) :
    ops ≤ (3*q+16*(current-rank+cut+1))*price+tail := by
  have balance : current = current-rank+rank := (Nat.sub_add_cancel order).symm
  conv at paid => rhs; arg 2; lhs; rw [balance]
  nlinarith only [paid,Nat.zero_le (live*price)]

/-- The charge field returned to the bridge driver is paid by this frame's
actual queue, score drop, final frozen cut and compact continuation. -/
theorem run_payment (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*Multiflow.DoubleClique.value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c)) :
    WarmPayment G c (by omega) (by omega) S vs.length (run hn hm S G c vs a normal base cost cache room leaves).ops leaves := by
  let finish := MixedMeasuredFrame.Rounded.finish (by omega : 0<n) (by omega : 0<m) G c leaves
  have result := driver_paid hn hm S (ForkTagPotential.mass G c) G c le_rfl finish (S+1) G c vs a normal.1
    (fun v h => by rw [normal.2 v h]; exact ⟨2,rfl⟩) (fun v h => (normal.2 v h).le) base cost cache room
    le_rfl le_rfl (Nat.lt_succ_of_le room)
  obtain ⟨H,d,b,x,mass,cap,dim,unique,rank,pay⟩ := result
  refine ⟨H,d,b,x,mass,cap,dim,unique,?_⟩
  let out := run hn hm S G c vs a normal base cost cache room leaves
  let p := unitPrice n m S
  change out.ops+(a.live.card+16*score H d)*p≤(finish H d b x mass cap).2+
    (3*vs.length+16+16*score G c+16*x.cut.length)*p at pay
  exact run_balance rank pay

end Multiflow.DoubleClique.Island.RoundedRankedWarm
