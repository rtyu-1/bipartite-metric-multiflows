import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArchiveLeaf
import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelFinish
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
import Multiflow.Complexity.Recursion.DoubleCliqueEmptyBridgeRead
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueTightCenterLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueDisjointStarLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinSolve
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenConnectivity
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBinsPhaseWork
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildTerminals

/-! Solve a nonempty connected frozen boundary from its archived physical
edge certificates. No block labels, local reports, or owner are inputs. -/
namespace Karzanov.DoubleClique.Island.ArchivedFrozenLeaf
open GeneratorAssembly CutParity NoSleeves LiveCore ForkGridPhase Frozen
open OptimizedPricing.SparseNewton
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m}

private def afterMidpoint (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀ i,c i≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) (otherwise : Unit → Answer G c 2) :=
  have existsOpt : ∃ F,Optimal G c F := by
    obtain ⟨F,opt,_⟩ := (OptimizedPricing.BoundedQuery.physical_optimum (G:=G) hn hm c).1
    exact ⟨F,opt⟩
  EmptyBridgeRead.orElse (by decide : 0<2) c base existsOpt cost fun _ =>
    DisjointStarLeaf.orElse (by decide : 0<2) c base existsOpt cost fun _ =>
      TightCenterLeaf.orElse hn hm c u eu base existsOpt cost otherwise

/-- Terminal shapes that admit a direct construction at the cached optimum. -/
def simple (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀ i,c i≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) (otherwise : Unit → Answer G c 2) :=
  MidpointGridLeaf.orElse hn hm c u eu base cost fun _ =>
    afterMidpoint hn hm c u eu base cost otherwise

private def bridgeChild (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2)
    (H : Network n m) (d : Fin H.nE → ℕ) (normal : UnitFour H d) :
    AlgorithmArithmeticSparse.Work (Answer H d 2) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let scalar := OptimizedPricing.BoundedQuery.scalarReport (G:=H) pn pm d
  let eu : InnerEuler H d := fun v hv => by rw [normal.2 v hv]; decide
  let leaf : FrozenBatchGrid.Leaf hn hm 2 := fun o u even base cost _ _ =>
    simple pn pm o.capacity u even base cost fun _ =>
      BoundedGridSearch.solveAtValue (by decide : 0<2) o.capacity base cost (grid o.graph o.capacity even)
  let run := FrozenBatchGrid.solveAtValue hn hm (by decide : 0<2) leaf H d normal.1 eu scalar.value
    (attained pn pm rfl)
  let r := run.out
  exact ⟨r.answer,scalar.ops+r.forkOps+r.selectorOps+r.forkReadOps+r.tagReadOps⟩

abbrev BridgeMiss (n m : ℕ) (hn : 2≤n) (hm : 2≤m) := (H : Network n m) → (d : Fin H.nE→ℕ) →
  (base : ℕ) → (data : FrozenInput H d base) → NoDirect d →
  (∀ u v, Ordinary H u → Ordinary H v → Relation.ReflTransGen (OrdinaryLink H d) u v) →
  data.cut=[] → MidpointQuery.accepts H d ⟨0,by omega⟩ ⟨0,by omega⟩ base=false →
  BridgeSearch.scan H=none → Answer H d 2

def emptyConnectedWith (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2)
    (otherwise : BridgeMiss n m hn hm) : FrozenBinsPhaseWork.EmptyFinish n m :=
  fun H d base data nd conn empty =>
  let eu : InnerEuler H d := fun v hv => by rw [data.normal.2 v hv]; decide
  if mid : MidpointQuery.accepts H d ⟨0,by omega⟩ ⟨0,by omega⟩ base=true then
    MidpointGridLeaf.solve (by omega) (by omega) d data.normal.1 eu base data.attained nd mid
  else
    afterMidpoint (by omega) (by omega) d data.normal.1 eu base data.attained fun _ =>
      BridgeArchiveLeaf.run hn hm base data nd conn empty
        (Bool.eq_false_iff.mpr mid) (fun Q b norm _ _ =>
          BridgeChildTerminals.run hn hm b norm grid (fun pa pb g J z normal => bridgeChild pa pb g J z normal))
        (otherwise H d base data nd conn empty (Bool.eq_false_iff.mpr mid))

def emptyConnected (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) : FrozenBinsPhaseWork.EmptyFinish n m :=
  emptyConnectedWith hn hm grid fun H d base data _ _ _ _ _ =>
    let eu : InnerEuler H d := fun v hv => by rw [data.normal.2 v hv]; decide
    CanonicalGridLeaf.orElse (by omega) (by omega) d data.one base data.attained fun _ =>
      BoundedGridSearch.solveAtValue (by decide : 0<2) d base data.attained (grid H d eu)

def connectedLeaf (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) : ConnectedFinish n m 2 :=
  fun H d base data nd conn =>
    (FrozenBinsPhaseWork.connected hn hm (emptyConnected hn hm grid) H d base data nd conn).value

def withoutDirect (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) : NoDirectFinish n m 2 :=
  fun H d base data nd =>
    (FrozenBinsPhaseWork.withoutDirect hn hm (emptyConnected hn hm grid) H d base data nd).value

def finishMeasuredWith (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) (otherwise : BridgeMiss n m hn hm)
    (base : ℕ) {d : Fin G.nE→ℕ} (data : FrozenInput G d base) : FrozenBinsPhaseWork.Report G d :=
  FrozenBinsPhaseWork.run hn hm (emptyConnectedWith hn hm grid otherwise) base data

def finishMeasured (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) (base : ℕ) {d : Fin G.nE→ℕ}
    (data : FrozenInput G d base) : FrozenBinsPhaseWork.Report G d :=
  FrozenBinsPhaseWork.run hn hm (emptyConnected hn hm grid) base data

theorem finishMeasured_work (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) (base : ℕ) {d : Fin G.nE→ℕ}
    (data : FrozenInput G d base) (S : ℕ) (room : PhysicalBlock.compactScope G≤S) :
    (finishMeasured hn hm grid base data).frozenOps ≤
      310000*(2*G.nE+1)*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) :=
  FrozenBinsPhaseWork.run_work hn hm (emptyConnected hn hm grid) base data S room

def finish (hn : 2≤n) (hm : 2≤m) (grid : EulerBound n m 2) : Finish n m 2 :=
  fun _ _ base data => (finishMeasured hn hm grid base data).answer

end Karzanov.DoubleClique.Island.ArchivedFrozenLeaf
