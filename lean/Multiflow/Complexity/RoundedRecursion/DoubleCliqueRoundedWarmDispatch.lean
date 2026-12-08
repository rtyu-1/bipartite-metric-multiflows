import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmTransport
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedBinDifferential

/-! Exact transport of the actual frozen-bin label and connected-component
fees all the way through a warm frame. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm

open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore BridgeMassOrder ScopedFrozenBins
open ScopedFrozenBins.Rounded

variable {n m : ℕ}

private def positiveRows {G : Network n m} {c : Fin G.nE→ℕ} (r : Work (Answer G c 2)) :
    UnitCleanup.Rows G c 2 × ℕ :=
  (⟨RawPaths.positiveCounts r.value.val,RawPaths.positiveCounts_optimal r.value.property,
    fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2⟩,r.ops+r.value.val.length)

private theorem positiveRows_fee {G : Network n m} {c : Fin G.nE→ℕ}
    (x y : Work (Answer G c 2)) (fee : ℕ) (answer : y.value=x.value) (ops : y.ops=x.ops+fee) :
    positiveRows y=((positiveRows x).1,(positiveRows x).2+fee) := by
  cases x; cases y
  dsimp at answer ops
  subst_vars
  simp only [positiveRows]
  congr 1
  omega

/-- Tag each bin callback at its own invocation and charge the shared label
only on the disconnected branch that reads it. -/
def markedFinish (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c))
    (fee : LabelFee n m) (mark : LeafVisit n m → ℕ) :
    RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ :=
  fun H d b x mass rank =>
    let done : ConnectedUnder n m 2 (ScoreBound n m (ForkTagPotential.mass H d) (score H d)) :=
      fun J z p t nd reach room => leaves H d b x mass rank J z p t nd reach room.1 room.2
    positiveRows (ScopedFrozenBins.Rounded.runUnder hn hm (by decide : 0<2) H d b x (countLeaves mark done) ⟨le_rfl,le_rfl⟩ fee)

def dispatchFee (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) (mark : LeafVisit n m → ℕ) : EndpointFee n m :=
  fun H d b x => sharedCharge 2 H d fee + ((frameVisits hn hm 2 b x).map mark).sum

theorem markedFinish_transport (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c))
    (fee : LabelFee n m) (mark : LeafVisit n m → ℕ) :
    FinishTransport (dispatchFee hn hm fee mark) (MixedMeasuredFrame.Rounded.finish hn hm G c leaves)
      (markedFinish hn hm G c leaves fee mark) := by
  intro H d b x mass rank
  let done : ConnectedUnder n m 2 (ScoreBound n m (ForkTagPotential.mass H d) (score H d)) :=
    fun J z p t nd reach room => leaves H d b x mass rank J z p t nd reach room.1 room.2
  let good : ScoreBound n m (ForkTagPotential.mass H d) (score H d) H d := ⟨le_rfl,le_rfl⟩
  have exactFee := dispatcher_exact hn hm (by decide : 0<2) done b x good fee mark
  apply positiveRows_fee (ScopedFrozenBins.Rounded.runUnder hn hm (by decide : 0<2) H d b x done good)
  · exact exactFee.1
  · simpa only [dispatchFee, Nat.add_assoc] using exactFee.2

theorem surveyed_dispatch_exact (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S)
    (leaves : MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c))
    (fee : LabelFee n m) (mark : LeafVisit n m → ℕ) :
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let real := surveyed hn hm S G c vs a normal base cost cache room leaves
    let metered := surveyedWith hn hm S G c vs a normal base cost cache room (markedFinish pn pm G c leaves fee mark)
    let x := real.2.endpoint.out
    metered.1=real.1 ∧ metered.2.sites=real.2.sites ∧ metered.2.endpoint=real.2.endpoint ∧
      metered.2.ops=real.2.ops+sharedCharge 2 x.graph x.cap fee+((frameVisits pn pm 2 x.base x.data).map mark).sum := by
  obtain ⟨rows,sites,stop,ops⟩ := surveyed_transport hn hm S G c vs a normal base cost cache room leaves
    _ _ (markedFinish_transport (by omega) (by omega) G c leaves fee mark)
  exact ⟨rows,sites,stop,by simpa only [dispatchFee, Nat.add_assoc] using ops⟩

end Multiflow.DoubleClique.Island.RoundedRankedWarm
