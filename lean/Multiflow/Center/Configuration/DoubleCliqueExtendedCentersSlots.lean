import Multiflow.Center.Configuration.DoubleCliqueExtendedCentersCore
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrances

/-! Positively weighted center slots have original physical middle walks.
The fee formula keeps the original interior and each attached sleeve. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry Sewing RealSewing
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

noncomputable def centerFee (fee : Fin G.nE → ℕ) : D.CenterSlot classify → ℕ
  | .inl (i,_) => fee (D.bankSegment i).first.edge
  | .inr (.inl _) => 0
  | .inr (.inr (r,i,j)) => D.centerArmFee classify i (D.islandSegment r).first.edge fee +
      (D.islandSegment r).core.original.price fee + D.centerArmFee classify j (D.islandSegment r).last.edge fee

theorem centerEndContact_of_positive {a : D.End} {i : D.CState classify}
    (pos : 0 < D.contact M classify a i) : D.CenterEndContact M classify a i := by
  cases i with
  | inl i =>
    obtain ⟨ha,hb,flow⟩ := D.endTraffic_positive M pos
    exact ⟨⟨a,ha⟩,⟨D.entryEnd classify i,hb⟩,rfl,rfl,flow⟩
  | inr p =>
    change 0 < (if p.val.1 = a then D.mass a else 0) at pos
    split at pos <;> first | assumption | exact (lt_irrefl _ pos).elim

theorem core_slot_positive {r : D.Record} {i j : D.CState classify}
    (pos : 0 < D.localCenterWeight M classify r i j) :
    coreRecord (D.chosenKind classify r) = true ∧
    D.CenterEndContact M classify (D.endAt r false) i ∧
    D.CenterEndContact M classify (D.endAt r true) j := by
  unfold localCenterWeight at pos
  split at pos
  · rename_i h
    have prod := (div_pos_iff_of_pos_right (D.core_mass classify h)).mp pos
    have left := pos_of_mul_pos_left prod (D.contact_nonneg M classify _ _)
    have right := pos_of_mul_pos_right prod (D.contact_nonneg M classify _ _)
    exact ⟨h,D.centerEndContact_of_positive M classify left,D.centerEndContact_of_positive M classify right⟩
  · exact (lt_irrefl _ pos).elim

noncomputable def realizeSlot (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
    (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
    (z : D.CenterSlot classify) (pos : 0 < D.centerWeight M classify z) :
    D.RealizedMiddle classify (D.centerLeft classify z) (D.centerRight classify z)
      (fun fee => D.centerFee classify fee z) := by
  classical
  rcases z with ⟨i,j⟩ | ⟨i,p⟩ | ⟨r,i,j⟩
  · change 0 < D.seamWeight M classify i j at pos
    unfold seamWeight at pos
    split at pos
    · exact (lt_irrefl _ pos).elim
    · choose ha hb flow using D.endTraffic_positive M pos
      exact D.extendedSeam M classify crossings i j ⟨_,ha⟩ ⟨_,hb⟩ rfl rfl flow
  · change 0 < D.terminalWeight classify i p at pos
    unfold terminalWeight at pos
    split at pos
    · exact D.extendedTerminalEntry classify dual original i p (by assumption)
    · exact (lt_irrefl _ pos).elim
  · obtain ⟨core,hi,hj⟩ := D.core_slot_positive M classify pos
    cases tag : D.chosenKind classify r with
    | none => simp [tag,coreRecord] at core
    | some k =>
      cases k with
      | bank f b s => simp [tag,coreRecord] at core
      | neutral b s t => exact D.extendedNeutralCenter M classify crossings dual original r tag i j hi hj
      | cross a b => exact D.extendedCrossCenter M classify r tag i j hi hj

abbrev PositiveSlot := {z : D.CenterSlot classify // 0 < D.centerWeight M classify z}

theorem sum_positive_slots (f : D.CenterSlot classify → ℝ) (atZero : ∀ z, D.centerWeight M classify z = 0 → f z = 0) :
    (∑ z : D.PositiveSlot M classify, f z.val) = ∑ z, f z := by
  classical
  have split := Fintype.sum_subtype_add_sum_subtype (fun z => 0 < D.centerWeight M classify z) f
  have nothing : (∑ z : {z : D.CenterSlot classify // ¬ 0 < D.centerWeight M classify z}, f z.val) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    exact atZero z.val (le_antisymm (le_of_not_gt z.property) (D.centerWeight_nonneg M classify z.val))
  rwa [nothing,add_zero] at split

theorem positive_entrances (i : D.CState classify) :
    entrances (fun z : D.PositiveSlot M classify => D.centerLeft classify z.val)
      (fun z => D.centerRight classify z.val) (fun z => D.centerWeight M classify z.val) i =
    entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) i := by
  unfold entrances
  let f := fun z =>
    (if D.centerLeft classify z = i then D.centerWeight M classify z else 0) +
    (if D.centerRight classify z = i then D.centerWeight M classify z else 0)
  have h := D.sum_positive_slots M classify f (fun z hz => by simp [f,hz])
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;>
    dsimp only [f] <;> split_ifs <;> rfl

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

