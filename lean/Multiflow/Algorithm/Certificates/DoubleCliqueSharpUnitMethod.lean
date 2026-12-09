import Multiflow.Complexity.Recursion.DoubleCliqueWarmArchiveRun
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenScopeRate

/-! The normalized child can retain its queue through loop and two-arm
cleanups. The generic single-phase entry remains available to callers
supplying a leaf. Both return the actual physical rows and their charges. -/
namespace Multiflow.DoubleClique.Island.SharpUnitMethod
open GeneratorAssembly
variable {n m k D : ℕ}

structure PaidFinish (hn : 2≤n) (hm : 2≤m) (k : ℕ) where
  solve : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) ℕ
  bound : ∀ H d b data stop D,1+H.nV+H.nE≤D →
    (solve H d b data stop).2 ≤ FrozenBatchRate.blockFactor*FrozenBatchRate.driverBudget D

inductive Method (hn : 2≤n) (hm : 2≤m) (k : ℕ) where
  | single (leaf : FrozenBatchGrid.Leaf hn hm k)
  | clean (finish : LiveCore.Finish n m k)
  | measured (finish : PaidFinish hn hm k)

instance {hn : 2≤n} {hm : 2≤m} : Coe (FrozenBatchGrid.Leaf hn hm k) (Method hn hm k) := ⟨.single⟩

structure Result (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  answer : ForkGridPhase.Answer G c k
  scanOps : ℕ
  readOps : ℕ
  finishOps : ℕ

def factor {hn : 2≤n} {hm : 2≤m} : Method hn hm k → ℕ
  | .single _ => 100
  | .clean _ | .measured _ => 420

theorem factor_le {hn : 2≤n} {hm : 2≤m} (method : Method hn hm k) : factor method≤420 := by
  cases method <;> simp only [factor] <;> decide

def run (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : Method hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) : Result G c k :=
  match method with
  | .single leaf =>
    let eu : InnerEuler G c := fun v hv => by rw [four.2 v hv];exact ⟨2,rfl⟩
    let r := FrozenBatchGrid.solve hn hm hk leaf G c four.1 eu
    ⟨r.answer,r.forkOps+r.selectorOps,r.forkReadOps+r.tagReadOps,0⟩
  | .clean finish =>
    let r := WarmArchiveGrid.solveClean hn hm hk finish G c four
    ⟨r.answer,r.forkOps+r.selectorOps,r.forkReadOps+r.tagReadOps+(r.cleanupOps+r.cleanupReadOps),0⟩
  | .measured finish =>
    let r := WarmArchiveGrid.solveCleanObserved hn hm hk finish.solve G c four
    ⟨r.answer,r.forkOps+r.selectorOps,r.forkReadOps+r.tagReadOps+(r.cleanupOps+r.cleanupReadOps),
      r.compactOps+r.boundaryOps+r.payload⟩

theorem run_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : Method hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := run hn hm hk method G c four
    r.scanOps≤FrozenBatchRate.driverBudget D ∧ r.readOps≤(factor method*(k+1))*D^3 := by
  cases method with
  | single leaf => exact FrozenBatchGrid.solve_work hn hm hk leaf G c _ _ fits
  | clean finish =>
    obtain ⟨scan,reads,clean⟩ := WarmArchiveGrid.solveClean_work hn hm hk finish G c four fits
    refine ⟨scan,(Nat.add_le_add reads clean).trans_eq ?_⟩
    dsimp only [factor]
    ring

  | measured finish =>
    obtain ⟨scan,reads,clean⟩ := WarmArchiveGrid.solveCleanObserved_work hn hm hk finish.solve G c four fits
    exact ⟨scan,(Nat.add_le_add reads clean).trans_eq (by dsimp only [factor]; ring)⟩

theorem run_finish (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : Method hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    (run hn hm hk method G c four).finishOps ≤ (2+FrozenBatchRate.blockFactor)*FrozenBatchRate.driverBudget D := by
  cases method with
  | single _ | clean _ => exact Nat.zero_le _
  | measured finish =>
    have first := (WarmArchiveGrid.solveCleanObserved_boundary hn hm hk finish.solve G c four fits).1
    have last := WarmArchiveGrid.solveCleanObserved_payload hn hm hk finish.solve G c four fits
      (fun v => v ≤ FrozenBatchRate.blockFactor*FrozenBatchRate.driverBudget D)
      (fun H d b data stop room => finish.bound H d b data stop D room)
    exact (Nat.add_le_add first last).trans_eq (Nat.add_mul ..).symm

end Multiflow.DoubleClique.Island.SharpUnitMethod
