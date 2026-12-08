import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssembly
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridSewingAtoms
import Multiflow.Model.Networks.DoubleCliqueTerminalBankSystem

/-! Equal-weight physical packets follow deterministic branches. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)

def GridMass (k : ℕ) (v : ℝ) : Prop := ∃ u : ℕ, (k : ℝ) * v = u

variable {k : ℕ}

private theorem gridSum {T : Type} [Fintype T] (f : T → ℝ) (h : ∀ t, GridMass k (f t)) :
    GridMass k (∑ t, f t) := by
  classical
  choose a eq using h
  refine ⟨∑ t, a t,?_⟩
  simp only [Finset.mul_sum,eq,Nat.cast_sum]

private theorem gridIf (p : Prop) [Decidable p] {v : ℝ} (hv : GridMass k v) :
    GridMass k (if p then v else 0) := by
  split
  · exact hv
  · exact ⟨0,by norm_num⟩

theorem SleeveMatching.between_grid (hk : 0 < k) {T : Type} [DecidableEq T]
    (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1 / (k : ℝ))
    (send receive : D.MarkedEnd sleeve → Option T) (i j : T) :
    GridMass k (M.between send receive i j) := by
  apply gridSum
  intro b
  apply gridIf
  apply gridSum
  intro a
  apply gridIf
  rcases traffic a b with h|h
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; field_simp⟩

variable (hk : 0 < k) (atom : D.GridAtomic k)
  (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1 / (k : ℝ))
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (terminal : D.TerminalLinks (sleeve := sleeve) classify)

include hk atom traffic crossings in
theorem grid_branchShare (i : D.BankState (D.chosenKind classify)) (a : D.BankChoice M classify i) :
    D.branchShare M classify i a = 1 / (k : ℝ) := by
  have quantized : GridMass k (D.branchShare M classify i a) := by
    obtain ⟨o,h⟩ := a
    cases o with
    | none => exact ⟨1,by change (k : ℝ) * D.recordMass i.val.1 = _; rw [atom]; field_simp⟩
    | some r => exact M.between_grid D hk traffic _ _ _ _
  obtain ⟨j,eq⟩ := quantized
  have pos := D.branchShare_positive M classify i a
  have small : D.branchShare M classify i a ≤ 1 / (k : ℝ) := by
    rw [← atom i.val.1,← D.branchShare_sum M classify crossings]
    exact Finset.single_le_sum (fun b _ => (D.branchShare_positive M classify i b).le) (Finset.mem_univ a)
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have posj : (0 : ℝ) < j := eq ▸ mul_pos kp pos
  have hj : 0 < j := by exact_mod_cast posj
  have lower : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact small.antisymm ((div_le_iff₀ kp).mpr (by linarith [mul_comm (k : ℝ) (D.branchShare M classify i a)]))

include hk atom traffic in
theorem grid_prob (i : D.TerminalBankState (D.chosenKind classify)) (a : D.ExtendedChoice M classify i) :
    (D.terminalBankSystem M classify crossings terminal).prob i a = 1 := by
  cases i with
  | inl i =>
    change D.branchShare M classify i a / D.recordMass i.val.1 = 1
    rw [D.grid_branchShare M hk atom traffic classify crossings i a,atom]
    exact div_self (by positivity)
  | inr i => exact D.extended_private_probability M classify crossings terminal i a

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
