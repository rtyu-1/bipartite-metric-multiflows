import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssembly
import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyAtoms
import Multiflow.Model.Networks.DoubleCliqueTerminalBankSystem

/-! A matching of half-mass atoms makes the native physical bank system
deterministic, including its auxiliary true-terminal arms. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)

def HalfGridWeight (v : ℝ) : Prop := ∃ u : ℕ, 2 * v = u

private theorem halfSum {T : Type} [Fintype T] (f : T → ℝ) (h : ∀ t, HalfGridWeight (f t)) :
    HalfGridWeight (∑ t, f t) := by
  classical
  choose a eq using h
  refine ⟨∑ t, a t,?_⟩
  simp only [Finset.mul_sum,eq,Nat.cast_sum]

private theorem halfIf (p : Prop) [Decidable p] {v : ℝ} (hv : HalfGridWeight v) :
    HalfGridWeight (if p then v else 0) := by
  split
  · exact hv
  · exact ⟨0,by norm_num⟩

theorem SleeveMatching.between_half {T : Type} [DecidableEq T]
    (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2)
    (send receive : D.MarkedEnd sleeve → Option T) (i j : T) :
    HalfGridWeight (M.between send receive i j) := by
  apply halfSum
  intro b
  apply halfIf
  apply halfSum
  intro a
  apply halfIf
  rcases traffic a b with h|h
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; norm_num⟩

variable (atom : D.Atomic)
  (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (terminal : D.TerminalLinks (sleeve := sleeve) classify)

include atom traffic crossings in
theorem atomic_branchShare (i : D.BankState (D.chosenKind classify)) (a : D.BankChoice M classify i) :
    D.branchShare M classify i a = 1/2 := by
  have quantized : HalfGridWeight (D.branchShare M classify i a) := by
    obtain ⟨o,h⟩ := a
    cases o with
    | none => exact ⟨1,by change 2 * D.recordMass i.val.1 = _; rw [atom]; norm_num⟩
    | some r => exact M.between_half D traffic _ _ _ _
  obtain ⟨k,eq⟩ := quantized
  have pos := D.branchShare_positive M classify i a
  have small : D.branchShare M classify i a ≤ 1/2 := by
    rw [← atom i.val.1,← D.branchShare_sum M classify crossings]
    exact Finset.single_le_sum (fun b _ => (D.branchShare_positive M classify i b).le) (Finset.mem_univ a)
  have posk : 0 < (k : ℝ) := by linarith
  have hk : 0 < k := by exact_mod_cast posk
  have lower : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

include atom traffic in
theorem atomic_prob (i : D.TerminalBankState (D.chosenKind classify)) (a : D.ExtendedChoice M classify i) :
    (D.terminalBankSystem M classify crossings terminal).prob i a = 1 := by
  cases i with
  | inl i =>
    change D.branchShare M classify i a / D.recordMass i.val.1 = 1
    rw [D.atomic_branchShare M atom traffic classify crossings i a,atom]
    norm_num
  | inr i => exact D.extended_private_probability M classify crossings terminal i a

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
