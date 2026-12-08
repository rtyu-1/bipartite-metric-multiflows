import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblySystem
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrances

/-! Center pieces have mass zero or one half when the local records are
unit packets and matched by a bijection on every physical sleeve. This
includes the two independently matched ends of a neutral record. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (atom : D.Atomic) (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

include traffic in
theorem atomic_endTraffic (a b : D.End) : D.endTraffic M a b = 0 ∨ D.endTraffic M a b = 1/2 := by
  unfold endTraffic
  split <;> try exact Or.inl rfl
  split <;> first | exact traffic _ _ | exact Or.inl rfl

include atom traffic in
theorem atomic_contact (a : D.End) (s : D.CState classify) :
    D.contact M classify a s = 0 ∨ D.contact M classify a s = 1/2 := by
  cases s with
  | inl i => exact D.atomic_endTraffic M traffic a _
  | inr p =>
    simp only [contact,atom.end_mass]
    split <;> simp

include atom traffic in
theorem atomic_centerWeight (z : D.CenterSlot classify) :
    D.centerWeight M classify z = 0 ∨ D.centerWeight M classify z = 1/2 := by
  rcases z with ⟨i,j⟩ | ⟨i,p⟩ | ⟨r,i,j⟩
  · simp only [centerWeight,seamWeight]
    split <;> first | exact Or.inl rfl | exact D.atomic_endTraffic M traffic _ _
  · simp only [centerWeight,terminalWeight,atom i.val.1]
    split <;> simp
  · simp only [centerWeight,localCenterWeight,atom r]
    split <;> try exact Or.inl rfl
    rcases D.atomic_contact M atom traffic classify (D.endAt r false) i with h|h <;>
      rcases D.atomic_contact M atom traffic classify (D.endAt r true) j with h'|h' <;>
      norm_num [h,h']

include atom traffic in
theorem atomic_centerGrid (z : D.CenterSlot classify) : HalfGridWeight (D.centerWeight M classify z) := by
  rcases D.atomic_centerWeight M atom traffic classify z with h|h
  · exact ⟨0,by rw [h]; norm_num⟩
  · exact ⟨1,by rw [h]; norm_num⟩

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
