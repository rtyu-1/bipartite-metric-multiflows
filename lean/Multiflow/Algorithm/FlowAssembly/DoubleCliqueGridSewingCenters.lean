import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridSewingSystem
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrances

/-! Quantization at the center of a physical journey, including a record
whose two ends have independently chosen mates. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  {k : ℕ} (hk : 0 < k) (atom : D.GridAtomic k) (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1 / (k : ℝ))
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

include traffic in
theorem grid_endTraffic (a b : D.End) : D.endTraffic M a b = 0 ∨ D.endTraffic M a b = 1 / (k : ℝ) := by
  unfold endTraffic
  split <;> try exact Or.inl rfl
  split <;> first | exact traffic _ _ | exact Or.inl rfl

include atom traffic in
theorem grid_contact (a : D.End) (s : D.CState classify) :
    D.contact M classify a s = 0 ∨ D.contact M classify a s = 1 / (k : ℝ) := by
  cases s with
  | inl i => exact D.grid_endTraffic M traffic a _
  | inr p =>
    simp only [contact,atom.end_mass]
    split <;> simp

include hk atom traffic in
theorem grid_centerWeight (z : D.CenterSlot classify) :
    D.centerWeight M classify z = 0 ∨ D.centerWeight M classify z = 1 / (k : ℝ) := by
  rcases z with ⟨i,j⟩ | ⟨i,p⟩ | ⟨r,i,j⟩
  · simp only [centerWeight,seamWeight]
    split <;> first | exact Or.inl rfl | exact D.grid_endTraffic M traffic _ _
  · simp only [centerWeight,terminalWeight,atom i.val.1]
    split <;> simp
  · simp only [centerWeight,localCenterWeight,atom r]
    split <;> try exact Or.inl rfl
    rcases D.grid_contact M atom traffic classify (D.endAt r false) i with h|h <;>
      rcases D.grid_contact M atom traffic classify (D.endAt r true) j with h'|h' <;>
      simp [h,h',show (k : ℝ) ≠ 0 by positivity]

include hk atom traffic in
theorem grid_centerGrid (z : D.CenterSlot classify) : GridMass k (D.centerWeight M classify z) := by
  rcases D.grid_centerWeight M hk atom traffic classify z with h|h
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; field_simp⟩

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
