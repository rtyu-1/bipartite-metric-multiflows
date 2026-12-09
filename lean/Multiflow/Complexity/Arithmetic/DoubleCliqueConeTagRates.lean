import Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
import Multiflow.Complexity.Arithmetic.DoubleCliqueConePositiveTagWork

/-! Per-generator bounds for the driver which restores both fork and tag
edits to physical paths. All bounds use the common bound on the normalized
input size to make them additive over cone pieces. -/
namespace Multiflow.DoubleClique.ConeTagRates
open Island Island.TagGridPhase
open private scanBudget_mono from Multiflow.Complexity.Arithmetic.DoubleCliqueConePositiveTagWork
open private bill bill_mono from Multiflow.Complexity.Arithmetic.DoubleCliqueConeForkTagWork
variable {n m k D : ℕ}

private theorem read_rates {S : ℕ} (pos : 1≤S) (terminals : n+m≤S) :
    readRate n m k S ≤ (100*(k+1))*S^2 ∧ tagRate n m k S ≤ (100*(k+1))*S^2 := by
  have a : S+15≤16*S := by omega
  have b : S+2≤3*S := by omega
  have c : 4*S+n+m+16≤21*S := by omega
  have d : k*S+k≤2*k*S := by
    calc k*S+k ≤ k*S+k*S := Nat.add_le_add_left (Nat.le_mul_of_pos_right k pos) _
         _ = _ := by ring
  have e : 2*k≤2*k*S^2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ pos)
  constructor
  · calc
      _ ≤ S*S+(16*S)*(k*(3*S)) := Nat.add_le_add (Nat.mul_le_mul_left S terminals)
        (Nat.mul_le_mul a (Nat.mul_le_mul_left k b))
      _ ≤ _ := by nlinarith only [Nat.zero_le (k*S^2), Nat.zero_le (S^2)]
  · calc
      _ ≤ (3*S)*(k*S)+(21*S)*(2*k*S)+2*k*S^2 := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul c d)) e
      _ ≤ _ := by nlinarith only [Nat.zero_le (k*S^2), Nat.zero_le (S^2)]

/-- Charge the entire physical drive, including the initial scalar, failed
fork and pure-edge probes, and both sorts of path recovery, up to its leaf. -/
theorem physical (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (H : Network n m) (c : Fin H.nE→ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler H c)
    (fits : 1+H.nV+11*H.nE≤D) :
    let r := solve hn hm hk leaf H c unit eu
    r.forkOps+r.selectorOps ≤ ConePositiveTagWork.budget D ∧
      r.forkReadOps+r.tagReadOps ≤ (100*(k+1))*D^3 := by
  let S := 1+H.nV+11*H.nE
  let r := solve hn hm hk leaf H c unit eu
  obtain ⟨edits,calls,pricing,reading⟩ := solve_work hn hm hk leaf H c unit eu
  change 2*(r.forks+r.tags)≤S at edits
  change r.forkCalls≤1+3*H.nV+12*r.forks+6*r.tags at calls
  change r.forkOps+r.selectorOps ≤ r.forkCalls*ForkTagPhases.rate S +
    (r.tags+1)*PositiveTagSelector.scanBudget S at pricing
  change r.forkReadOps+r.tagReadOps ≤ r.forks*readRate n m k S+r.tags*tagRate n m k S at reading
  have calls' : r.forkCalls≤9*S := by dsimp only [S] at *; omega
  have ft : r.forks+r.tags≤D := by omega
  have t : r.tags+1≤D+1 := by omega
  have charge : r.forkCalls*ForkTagPhases.rate S≤bill S :=
    (Nat.mul_le_mul_right _ calls').trans_eq (by
      unfold ForkTagPhases.rate PersistentCost.query ForkPhaseSchedule.multiplier bill
      ring)
  have terminals : n+m≤H.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective H.terminal H.terminal_injective
  have rates := read_rates (k:=k) (S:=D) (by omega) (terminals.trans (by omega))
  have rise : S≤D := fits
  have rf : readRate n m k S≤readRate n m k D := by unfold readRate; gcongr
  have rt : tagRate n m k S≤tagRate n m k D := by unfold tagRate; gcongr
  refine ⟨pricing.trans (Nat.add_le_add (charge.trans (bill_mono fits))
    (Nat.mul_le_mul t (scanBudget_mono fits))),reading.trans ?_⟩
  calc
    _ ≤ r.forks*((100*(k+1))*D^2)+r.tags*((100*(k+1))*D^2) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (rf.trans rates.1)) (Nat.mul_le_mul_left _ (rt.trans rates.2))
    _ = (r.forks+r.tags)*((100*(k+1))*D^2) := (Nat.add_mul ..).symm
    _ ≤ D*((100*(k+1))*D^2) := Nat.mul_le_mul_right _ ft
    _ = _ := by ring

end Multiflow.DoubleClique.ConeTagRates
