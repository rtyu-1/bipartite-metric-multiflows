import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchGrid
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchRate
import Multiflow.Complexity.Arithmetic.DoubleCliqueConeTagRates

/-! Open the scalar once and solve with the archive. The uniform budget
includes the opening solve and both kinds of physical path recovery. -/
namespace Multiflow.DoubleClique.Island.FrozenBatchGrid
open GeneratorAssembly ForkPhaseWork OptimizedPricing FrozenBatchSelector FrozenBatchPhase
open private F attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
open private fitSize from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private read_rates from Multiflow.Complexity.Arithmetic.DoubleCliqueConeTagRates
variable {n m k D : ℕ}

def solve (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀j,c j≤1) (eu : InnerEuler G c) :
    TagGridPhase.Report G c k :=
  let first := F (by omega : 0<n) (by omega : 0<m) G c
  let run := solveAtValue hn hm hk leaf G c unit eu first.value (attained (by omega) (by omega) rfl)
  let r := run.out
  {r with forkCalls := 1+r.forkCalls,forkOps := first.ops+r.forkOps}

/-- The actual metered recursion, including its own initial value query.
The leaf supplies the terminal stock. -/
theorem solve_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (fits : 1+G.nV+11*G.nE≤D) :
    let r := solve hn hm hk leaf G c unit eu
    r.forkOps+r.selectorOps ≤ FrozenBatchRate.driverBudget D ∧
      r.forkReadOps+r.tagReadOps≤(100*(k+1))*D^3 := by
  let S := 1+G.nV+11*G.nE
  let first := F (by omega : 0<n) (by omega : 0<m) G c
  have cost := attained (G:=G) (c:=c) (by omega : 0<n) (by omega : 0<m) (base:=first.value) rfl
  let t := solveAtValue hn hm hk leaf G c unit eu first.value cost
  have room := ForkTagPotential.unit_bound G c unit
  have sp : first.ops≤ForkTagPhases.rate S := scalar_le (by omega) (by omega) G c unit (s:=S) (fitSize room) le_rfl
  have edits := t.edits.trans room
  change 2*(t.out.forks+t.out.tags)≤S at edits
  have call : t.out.forkCalls≤3*G.nV+12*t.out.forks+6*t.out.tags :=
    t.calls.trans_eq (congrArg (fun z => 3*z+12*t.out.forks+6*t.out.tags) (List.length_finRange (n:=G.nV)))
  have calls : 1+t.out.forkCalls≤9*S := by dsimp only [S] at edits ⊢; omega
  have credits := t.credits
  change t.batches+0≤S+t.out.tags+1 at credits
  have batches : t.batches≤2*S+1 := by omega
  have phases : t.out.tags+1≤S+1 := by omega
  have initial : first.ops+t.out.forkOps≤9*S*ForkTagPhases.rate S := calc
    _ ≤ ForkTagPhases.rate S+t.out.forkCalls*ForkTagPhases.rate S := Nat.add_le_add sp t.forks
    _ = (1+t.out.forkCalls)*ForkTagPhases.rate S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ calls
  have rise : S≤D := fits
  have charged : t.out.selectorOps≤FrozenBatchRate.selectorBudget S :=
    t.selector.trans (Nat.add_le_add (Nat.mul_le_mul_right _ batches) (Nat.mul_le_mul_right _ phases))
  have V : G.nV≤S := by dsimp only [S]; omega
  have pos : 1≤S := by dsimp only [S]; omega
  have rates := read_rates (k:=k) (S:=S) pos ((SparseNewton.QueryBudget.terminal_count G).trans V)
  have count : t.out.forks+t.out.tags≤S := by omega
  refine ⟨(Nat.add_le_add initial charged).trans (FrozenBatchRate.driverBudget_mono fits),?_⟩
  change t.out.forkReadOps+t.out.tagReadOps≤_
  calc
    _ ≤ t.out.forks*((100*(k+1))*S^2)+t.out.tags*((100*(k+1))*S^2) :=
      Nat.add_le_add (t.reads.trans (Nat.mul_le_mul_left _ rates.1))
        (t.tagReads.trans (Nat.mul_le_mul_left _ rates.2))
    _ = (t.out.forks+t.out.tags)*((100*(k+1))*S^2) := (Nat.add_mul ..).symm
    _ ≤ S*((100*(k+1))*S^2) := Nat.mul_le_mul_right _ count
    _ = (100*(k+1))*S^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rise 3)

end Multiflow.DoubleClique.Island.FrozenBatchGrid
