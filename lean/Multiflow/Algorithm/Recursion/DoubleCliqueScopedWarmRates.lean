import Multiflow.Algorithm.Recursion.DoubleCliqueScopedWarm

/-! Local arithmetic of a complete mass-bounded warm frame, excluding
only its explicitly returned frozen callback payload. -/
namespace Multiflow.DoubleClique.Island.ScopedWarm
open GeneratorAssembly OptimizedPricing ForkPhaseWork
open private F from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
open private fitSize from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private read_rates from Multiflow.Complexity.Arithmetic.DoubleCliqueConeTagRates
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m k D : ℕ} {α : Type}

theorem run_frame (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (four : UnitFour G c) (finish : Finish n m k (ForkTagPotential.mass G c) α) (fits : 1+G.nV+11*G.nE≤D) :
    let r := run hn hm hk G c four finish
    let t := r.2.1
    r.2.2+t.forkOps+t.selectorOps+t.forkReadOps+t.tagReadOps+t.cleanupOps+t.cleanupReadOps+
      t.compactOps+t.boundaryOps+t.compactReadOps ≤ 3*FrozenBatchRate.driverBudget D+420*(k+1)*D^3+2*(k*D) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := 1+G.nV+11*G.nE
  let first := F pn pm G c
  let t := (run hn hm hk G c four finish).2.1
  have room := ForkTagPotential.unit_bound G c four.1
  have sp : first.ops≤ForkTagPhases.rate S := scalar_le pn pm G c four.1 (s:=S) (fitSize room) le_rfl
  have edits := t.edits.trans room
  change 2*(t.forks+t.tags)+t.cleans≤S at edits
  have call := t.queue.trans_eq (congrArg (fun j => 3*j+12*t.forks+6*t.tags+6*t.cleans)
    (List.length_finRange (n:=G.nV)))
  change t.calls≤3*G.nV+12*t.forks+6*t.tags+6*t.cleans at call
  have calls : 1+t.calls≤9*S := by dsimp only [S] at edits ⊢; omega
  have credits := t.credits
  change t.batches+0≤S+t.tags+t.cleans+1 at credits
  have batches : t.batches≤2*S+1 := by omega
  have phases : t.tags+t.cleans+1≤S+1 := by omega
  have firstScan : first.ops+t.forkOps≤9*S*ForkTagPhases.rate S := calc
    _ ≤ ForkTagPhases.rate S+t.calls*ForkTagPhases.rate S := Nat.add_le_add sp t.scan
    _ = (1+t.calls)*ForkTagPhases.rate S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ calls
  have charged : t.selectorOps≤FrozenBatchRate.selectorBudget S :=
    t.selector.trans (Nat.add_le_add (Nat.mul_le_mul_right _ batches) (Nat.mul_le_mul_right _ phases))
  have V : G.nV≤S := by dsimp only [S]; omega
  have pos : 1≤S := by dsimp only [S]; omega
  have rates := read_rates (k:=k) (S:=S) pos ((SparseNewton.QueryBudget.terminal_count G).trans V)
  have count : t.forks+t.tags≤S := by omega
  have read : t.forkReadOps+t.tagReadOps≤(100*(k+1))*D^3 := calc
    _ ≤ t.forks*((100*(k+1))*S^2)+t.tags*((100*(k+1))*S^2) :=
      Nat.add_le_add (t.reads.trans (Nat.mul_le_mul_left _ rates.1)) (t.tagReads.trans (Nat.mul_le_mul_left _ rates.2))
    _ = (t.forks+t.tags)*((100*(k+1))*S^2) := (Nat.add_mul ..).symm
    _ ≤ S*((100*(k+1))*S^2) := Nat.mul_le_mul_right _ count
    _ = (100*(k+1))*S^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits 3)
  have clean : t.cleans≤S := by omega
  have prep := t.cleanup.trans (Nat.mul_le_mul_right _ (show t.cleans+1≤2*S by omega))
  have back := t.cleanupReads.trans (Nat.mul_le_mul_right _ clean)
  change t.cleanupOps≤2*S*(96*S^2) at prep
  change t.cleanupReadOps≤S*(128*(k+1)*S^2) at back
  have all : t.cleanupOps+t.cleanupReadOps≤(320*(k+1))*S^3 :=
    (Nat.add_le_add prep back).trans (by nlinarith only [Nat.zero_le (k*S^3)])
  have compact : t.compactOps≤9*(S+1)^2 := t.compact
  have finalCalls : t.boundaryCalls≤S+1 := t.boundary
  have visit : BoundaryPriceWork.queryBudget S≤FrozenBatchSelector.visitBudget S := by
    have monotone := allowance_mono (show S≤S+4 by omega)
    unfold BoundaryPriceWork.queryBudget FrozenBatchSelector.visitBudget
    omega
  have ops : t.boundaryOps≤15*(S+1)^2+(S+1)*FrozenBatchSelector.visitBudget S :=
    t.prices.trans (Nat.add_le_add_left (Nat.mul_le_mul finalCalls visit) _)
  have small : (S+1)^2≤(S+1)*(S+1)^2 := Nat.le_mul_of_pos_left _ (by omega)
  have stage : S+1≤2*S+1 := by omega
  have mul := Nat.mul_le_mul_right (FrozenBatchSelector.visitBudget S) stage
  have budget : t.compactOps+t.boundaryOps≤2*FrozenBatchRate.driverBudget S := by
    unfold FrozenBatchRate.driverBudget FrozenBatchRate.selectorBudget
    nlinarith only [compact,ops,small,mul,Nat.zero_le ((S+1)*(S*S)),
      Nat.zero_le (S*ForkTagPhases.rate S),Nat.zero_le ((2*S+1)*FrozenBatchSelector.visitBudget S)]
  have price := (Nat.add_le_add firstScan charged).trans (FrozenBatchRate.driverBudget_mono fits)
  have compactPrice := budget.trans (Nat.mul_le_mul_left _ (FrozenBatchRate.driverBudget_mono fits))
  have cleanupPrice := all.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits 3))
  have paths := (t.compactReads trivial).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fits))
  change first.ops+t.forkOps+t.selectorOps+t.forkReadOps+t.tagReadOps+t.cleanupOps+t.cleanupReadOps+
    t.compactOps+t.boundaryOps+t.compactReadOps≤_
  nlinarith only [price,read,cleanupPrice,compactPrice,paths]

theorem run_payload (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (four : UnitFour G c) (finish : Finish n m k (ForkTagPotential.mass G c) α) (fits : 1+G.nV+11*G.nE≤D)
    (P : α → Prop) (accept : ∀ H d b input small,1+H.nV+H.nE≤D → P (finish H d b input small).2) :
    P (run hn hm hk G c four finish).2.1.payload :=
  (run hn hm hk G c four finish).2.1.checked P (fun H d b input small dim => accept H d b input small (dim.trans fits))

end Multiflow.DoubleClique.Island.ScopedWarm
