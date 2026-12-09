import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalBankTransfer
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryTerminal

/-! The exit of a classified local bank either crosses an ordinary sleeve
or ends at its own original terminal. In the terminal case the price of
the last edge is the entire remaining bank height. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Island Island.PortGeometry
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

theorem Arm.terminal_of_unmarked {base : Fin G.nV} (arm : Arm G (zeroComponent G c base))
    (unmarked : pricedSleeve c arm.edge = false) : ∃ t, arm.outside = G.terminal t := by
  classical
  by_contra! noTerminal
  have inside := zeroComponent_ordinary G c arm.gate.property
  have positive := positive_of_ordinary_crossing G c arm.edge arm.joins arm.gate.property
    arm.exterior noTerminal
  have ends : Ordinary G (G.edge arm.edge).1 ∧ Ordinary G (G.edge arm.edge).2 := by
    rcases arm.joins with h|h
    · rw [h]; exact ⟨inside,noTerminal⟩
    · rw [h]; exact ⟨noTerminal,inside⟩
  simp [pricedSleeve,positive,ends] at unmarked

namespace LocalStocks
variable (D : LocalStocks G c)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

/-- An arbitrary true terminal encountered at the selected exit is the
root stored in this bank state, with precisely its remaining height. -/
theorem terminal_exit_root (i : D.BankState (D.chosenKind classify))
    (dual : PinnedDuality G) (original : (D.bankSegment i).last.OriginalWitness)
    {t : Terminal n m} (atTerminal : (D.bankSegment i).last.outside = G.terminal t) :
    D.bankRoot i = t ∧ cutLength c (D.bankSegment i).last.edge = D.bankHeight i := by
  have tag := i.property
  unfold chosenKind at tag
  split at tag
  · rename_i pos
    have valid := (classify i.val.1 pos).kind_valid
    rw [Option.some.inj tag] at valid
    obtain ⟨_,color,_,_,exitRole⟩ := valid
    change (D.bankSegment i).last.blue = i.val.2.2.1 at color
    change (D.bankSegment i).last.role c i.val.2.2.1 = some (.toward (D.bankRoot i)) at exitRole
    have ends := (D.bankSegment i).last.terminal_cases dual original atTerminal
    rw [color,exitRole] at ends
    exact ends.toward_eq
  · contradiction

/-- Terminal counterpart to the positive bank-to-bank step. The original
route's physical arm supplies the terminal step and its empty successor. -/
noncomputable def terminal_bank_step (i : D.BankState (D.chosenKind classify))
    (dual : PinnedDuality G) (original : (D.bankSegment i).last.OriginalWitness)
    {t : Terminal n m} (atTerminal : (D.bankSegment i).last.outside = G.terminal t) :
    {link : PortMatch D.bankBase D.bankSegment D.bankRoot D.bankHeight i //
      link.target D.bankBase D.bankSegment D.bankRoot D.bankHeight = none} := by
  obtain ⟨atRoot,height⟩ := D.terminal_exit_root classify i dual original atTerminal
  exact ⟨.terminal (atTerminal.trans (congrArg G.terminal atRoot.symm)) height,rfl⟩

/-- In the normalized obstruction an unmarked exit determines the true
terminal and its original witness directly from the actual bank state. -/
noncomputable def obstruction_unmarked_step {k : ℕ} (B : NormalizedObstruction n m k)
    (hk : 0 < k) (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (positive : ∀ e, 0 < B.c e)
    (core : ∀ u, Ordinary B.G u → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val u))
    (stocks : LocalStocks B.G B.c)
    (classes : ∀ r : stocks.Record, 0 < stocks.recordMass r → SegmentClass B.c (stocks.islandSegment r))
    (i : stocks.BankState (stocks.chosenKind classes))
    (unmarked : pricedSleeve B.c (stocks.bankSegment i).last.edge = false) :
    {link : PortMatch stocks.bankBase stocks.bankSegment stocks.bankRoot stocks.bankHeight i //
      link.target stocks.bankBase stocks.bankSegment stocks.bankRoot stocks.bankHeight = none} := by
  let arm := (stocks.bankSegment i).last
  have original := obstruction_arm_witness B hk hn hm dual positive core arm
  have endpt := arm.terminal_of_unmarked unmarked
  exact stocks.terminal_bank_step classes i (dual B.G) original endpt.choose_spec

end LocalStocks
end Multiflow.DoubleClique.CutParity.Recovery
