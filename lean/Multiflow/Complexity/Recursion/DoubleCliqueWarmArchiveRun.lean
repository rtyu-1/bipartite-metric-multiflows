import Multiflow.Complexity.Recursion.DoubleCliqueWarmArchiveGrid
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchRun

/-! Open the unit graph's scalar once. The archive, the pending vertices,
and the objective are threaded across all fork, tag and cleanup steps.
Their total arithmetic cost uses the same short-cone rate. -/
namespace Multiflow.DoubleClique.Island.WarmArchiveGrid
open GeneratorAssembly ForkPhaseWork OptimizedPricing ForkGridPhase
open private F attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
open private fitSize from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private read_rates from Multiflow.Complexity.Arithmetic.DoubleCliqueConeTagRates
variable {n m k D : ℕ} {α : Type}

structure Report (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) (α : Type := Unit) extends Charges where
  payload : α
  answer : Answer G c k
  positive : ∀ z∈answer.val,0<z.2

/-- The frozen finish may reuse every failed fork query at the final
compact graph; no extra label minimization is needed to hand these off. -/
def solveCleanObserved (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) : Report G c k α :=
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let first := F pn pm G c
  let eu : InnerEuler G c := fun x h => by rw [four.2 x h]; exact ⟨2,rfl⟩
  let r := solveObserved hn hm hk finish G c four.1 eu (fun x h => (four.2 x h).le)
    first.value (attained pn pm rfl)
  ⟨{r.2.toCharges with calls:=1+r.2.calls,forkOps:=first.ops+r.2.forkOps},
    r.2.payload,⟨r.1.paths,r.1.optimal⟩,r.1.positive⟩

def solveCleanClosed (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishClosed n m k (by omega : 0<n) (by omega : 0<m)) (G : Network n m) (c : Fin G.nE→ℕ)
    (four : UnitFour G c) : Report G c k :=
  solveCleanObserved hn hm hk (fun H d b input stop => (finish H d b input stop,())) G c four

def solveClean (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : LiveCore.Finish n m k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) : Report G c k :=
  solveCleanClosed hn hm hk (fun H d b input _ => finish H d b input) G c four

theorem solveCleanObserved_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveCleanObserved hn hm hk finish G c four
    r.forkOps+r.selectorOps ≤ FrozenBatchRate.driverBudget D ∧
    r.forkReadOps+r.tagReadOps ≤ (100*(k+1))*D^3 ∧
    r.cleanupOps+r.cleanupReadOps ≤ (320*(k+1))*D^3 := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := 1+G.nV+11*G.nE
  let first := F pn pm G c
  have cost := attained (G:=G) (c:=c) pn pm (base:=first.value) rfl
  let eu : InnerEuler G c := fun x h => by rw [four.2 x h]; exact ⟨2,rfl⟩
  let t := (solveObserved hn hm hk finish G c four.1 eu (fun x h => (four.2 x h).le) first.value cost).2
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
  exact ⟨(Nat.add_le_add firstScan charged).trans (FrozenBatchRate.driverBudget_mono fits),read,
    all.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits 3))⟩

theorem solveCleanClosed_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishClosed n m k (by omega : 0<n) (by omega : 0<m))
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveCleanClosed hn hm hk finish G c four
    r.forkOps+r.selectorOps ≤ FrozenBatchRate.driverBudget D ∧
    r.forkReadOps+r.tagReadOps ≤ (100*(k+1))*D^3 ∧
    r.cleanupOps+r.cleanupReadOps ≤ (320*(k+1))*D^3 :=
  solveCleanObserved_work hn hm hk (fun H d b input stop => (finish H d b input stop,())) G c four fits

theorem solveClean_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : LiveCore.Finish n m k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveClean hn hm hk finish G c four
    r.forkOps+r.selectorOps ≤ FrozenBatchRate.driverBudget D ∧
    r.forkReadOps+r.tagReadOps ≤ (100*(k+1))*D^3 ∧
    r.cleanupOps+r.cleanupReadOps ≤ (320*(k+1))*D^3 :=
  solveCleanClosed_work hn hm hk _ G c four fits

/-- The last batch prices and compacts the actual frozen result only once.
It also preserves an arbitrary payload of its solver call. -/
theorem solveCleanObserved_boundary (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveCleanObserved hn hm hk finish G c four
    r.compactOps+r.boundaryOps ≤ 2*FrozenBatchRate.driverBudget D ∧
    r.boundaryCalls≤D+1 ∧ (Positive finish → r.compactReadOps≤2*(k*D)) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := 1+G.nV+11*G.nE
  let first := F pn pm G c
  let eu : InnerEuler G c := fun x h => by rw [four.2 x h]; exact ⟨2,rfl⟩
  let t := (solveObserved hn hm hk finish G c four.1 eu (fun x h => (four.2 x h).le) first.value (attained pn pm rfl)).2
  have compact : t.compactOps≤9*(S+1)^2 := t.compact
  have calls : t.boundaryCalls≤S+1 := t.boundary
  have visit : BoundaryPriceWork.queryBudget S≤FrozenBatchSelector.visitBudget S := by
    have monotone := allowance_mono (show S≤S+4 by omega)
    unfold BoundaryPriceWork.queryBudget FrozenBatchSelector.visitBudget
    omega
  have ops : t.boundaryOps≤15*(S+1)^2+(S+1)*FrozenBatchSelector.visitBudget S :=
    t.prices.trans (Nat.add_le_add_left (Nat.mul_le_mul calls visit) _)
  have small : (S+1)^2≤(S+1)*(S+1)^2 := Nat.le_mul_of_pos_left _ (by omega)
  have stage : S+1≤2*S+1 := by omega
  have mul := Nat.mul_le_mul_right (FrozenBatchSelector.visitBudget S) stage
  have budget : t.compactOps+t.boundaryOps≤2*FrozenBatchRate.driverBudget S := by
    unfold FrozenBatchRate.driverBudget FrozenBatchRate.selectorBudget
    nlinarith only [compact,ops,small,mul,Nat.zero_le ((S+1)*(S*S)),
      Nat.zero_le (S*ForkTagPhases.rate S),Nat.zero_le ((2*S+1)*FrozenBatchSelector.visitBudget S)]
  exact ⟨budget.trans (Nat.mul_le_mul_left _ (FrozenBatchRate.driverBudget_mono fits)),calls.trans (by omega),
    fun positive => (t.compactReads positive).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fits))⟩

theorem solveClean_boundary (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (finish : LiveCore.Finish n m k)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveClean hn hm hk finish G c four
    r.compactOps+r.boundaryOps ≤ 2*FrozenBatchRate.driverBudget D ∧
    r.boundaryCalls≤D+1 ∧ ((∀ H d base input,∀ z∈(finish H d base input).val,0<z.2) → r.compactReadOps≤2*(k*D)) := by
  have h := solveCleanObserved_boundary hn hm hk (fun H d b input _ => (finish H d b input,())) G c four fits
  exact ⟨h.1,h.2.1,fun pos => h.2.2 (fun H d b input _ => pos H d b input)⟩

/-- Every property of a frozen callback payload that holds on compact
inputs within D also holds for the actual payload of the complete solver. -/
theorem solveCleanObserved_payload (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D)
    (P : α → Prop) (accept : ∀ H d b data stop,1+H.nV+H.nE≤D → P (finish H d b data stop).2) :
    P (solveCleanObserved hn hm hk finish G c four).payload := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let first := F pn pm G c
  let eu : InnerEuler G c := fun x h => by rw [four.2 x h]; exact ⟨2,rfl⟩
  let r := solveObserved hn hm hk finish G c four.1 eu (fun x h => (four.2 x h).le) first.value (attained pn pm rfl)
  exact r.2.checked P (fun H d b data stop room => accept H d b data stop (room.trans fits))

/-- The measured arithmetic from the first scalar to the final compact
boundary and back to the initial physical rows. The user-supplied frozen
solver can return its own cost in the same payload. -/
theorem solveCleanObserved_total (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (finish : LiveCore.FinishObserved n m k (by omega : 0<n) (by omega : 0<m) α) (positive : Positive finish)
    (G : Network n m) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fits : 1+G.nV+11*G.nE≤D) :
    let r := solveCleanObserved hn hm hk finish G c four
    r.forkOps+r.selectorOps+r.forkReadOps+r.tagReadOps+r.cleanupOps+r.cleanupReadOps+
      r.compactOps+r.boundaryOps+r.compactReadOps ≤
      3*FrozenBatchRate.driverBudget D+420*(k+1)*D^3+2*(k*D) := by
  have w := solveCleanObserved_work hn hm hk finish G c four fits
  have f := solveCleanObserved_boundary hn hm hk finish G c four fits
  have a := f.2.2 positive
  nlinarith only [w.1,w.2.1,w.2.2,f.1,a]

end Multiflow.DoubleClique.Island.WarmArchiveGrid
