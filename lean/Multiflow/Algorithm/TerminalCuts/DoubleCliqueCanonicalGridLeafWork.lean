import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankWork

/-! Include the owner table, neighborhood scans, capacity arrays, ordinary
parity and the final comparison on both outcomes of the canonical attempt. -/
namespace Karzanov.DoubleClique.Island.CanonicalGridLeaf
open OptimizedPricing CanonicalCuts.ColorTable
variable {n m : ℕ} {G : Network n m}

private theorem evaluate_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (normal : UnitFour G c)
    (s : ℕ) (room : CanonicalBankSolve.slots G≤s) (input : Prepared G) (setup : ℕ) :
    (evaluate hn hm c unit base cost input setup).ops≤setup+256*s*ForkTagPhases.rate s+2 := by
  unfold evaluate
  split
  · rename_i ok
    have f (e) : input.capacity false e+input.capacity true e≤2*c e := by rw [input.same,shared,unit,Nat.mul_one]
    have even := (evenTest_iff input.capacity).mp (input.tested ▸ ok)
    have bank := CanonicalBankSolve.candidate_rate hn hm c input.capacity f even normal s room
    exact Nat.add_le_add_right (Nat.add_le_add_left bank setup) 2
  · dsimp only;omega

theorem attempt_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e=1)
    (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (normal : UnitFour G c)
    (s : ℕ) (room : CanonicalBankSolve.slots G≤s) :
    (attempt hn hm c unit base cost).ops≤320*s*ForkTagPhases.rate s := by
  have square : s^2≤ForkTagPhases.rate s := by
    have mul : 0<ForkPhaseSchedule.multiplier s := by unfold ForkPhaseSchedule.multiplier;positivity
    unfold ForkTagPhases.rate PersistentCost.query
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_mul_of_pos_right _ mul)
  let input := CanonicalCuts.ColorTable.prepare G
  have width : G.nV+n+m+G.nE+1≤s := by unfold CanonicalBankSolve.slots at room;omega
  have pos : 0<s := by omega
  have one : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s pos
  have setup : input.ops≤50*s^2 := by
    apply (prepare_bound G).trans
    have v : G.nV≤s := by omega
    have e : G.nE≤s := by omega
    have t : n+m≤s := by omega
    have slots := Nat.mul_le_mul v e
    have terminals := Nat.mul_le_mul v t
    nlinarith
  have full : s^2≤s*ForkTagPhases.rate s := square.trans (Nat.le_mul_of_pos_left _ pos)
  apply (evaluate_work hn hm c unit base cost normal s room input.value input.ops).trans
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end Karzanov.DoubleClique.Island.CanonicalGridLeaf
