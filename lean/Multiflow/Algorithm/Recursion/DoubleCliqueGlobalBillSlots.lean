import Multiflow.Algorithm.Certificates.DoubleCliqueGlobalBillTransfer
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrances

/-! Charge each realized central slot and bank to the stock record it uses.
Copy fees can distinguish red and blue on an individual physical edge. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (fee : Copies G → ℝ) (core : D.Record → ℝ)

noncomputable def contactFee (a : D.End) : D.CState classify → ℝ
  | .inl _ => fee (D.port a).key
  | .inr _ => 0

noncomputable def slotCost : D.CenterSlot classify → ℝ
  | .inl (i,_) => fee (D.bankSegment i).first.key
  | .inr (.inl _) => 0
  | .inr (.inr (r,i,j)) => D.contactFee classify fee (D.endAt r false) i + core r +
      D.contactFee classify fee (D.endAt r true) j

noncomputable def fragmentCost : D.CState classify → ℝ
  | .inl i => core i.val.1 + fee (D.bankSegment i).last.key
  | .inr p => fee (D.liftedPort p.val.1).key

variable (sleeve) in
noncomputable def recordCost (r : D.Record) : ℝ :=
  core r + fullOrHalf sleeve fee (D.port (D.endAt r false)).key +
    fullOrHalf sleeve fee (D.port (D.endAt r true)).key

private theorem entry_key (i : D.CBank classify) :
    (D.bankSegment i).first.key = (D.port (D.entryEnd classify i)).key := by
  rw [← D.lifted_bank_entry classify]
  exact D.port_map _ (fun _ a => a.key)

private theorem transfer_key {a b : D.End} (p : 0 < D.endTraffic M a b) :
    sleeve (D.port a).edge = true ∧ (D.port a).key = (D.port b).key := by
  obtain ⟨ha,hb,traffic⟩ := D.endTraffic_positive M p
  exact ⟨ha,(M.traffic_physical ⟨a,ha⟩ ⟨b,hb⟩ traffic).1⟩

private theorem compensate_contact {a : D.End} {i : D.CState classify}
    (p : 0 < D.contact M classify a i) :
    D.contactFee classify fee a i - D.entryPotential (sleeve := sleeve) classify fee i =
      fullOrHalf sleeve fee (D.port a).key := by
  cases i with
  | inl i =>
    obtain ⟨marked,same⟩ := D.transfer_key M p
    change fee (D.port a).key - fullOrHalf sleeve fee (D.bankSegment i).first.key = _
    rw [D.entry_key classify i,← same]
    simp only [fullOrHalf,Arm.key,marked,if_true]
    ring
  | inr i =>
    change 0 < (if i.val.1 = a then D.mass a else 0) at p
    split at p
    · rename_i eq
      subst a
      have unmarked := D.private_unmarked (good := good) classify i
      change 0 - -fee (D.liftedPort i.val.1).key = _
      rw [D.port_map i.val.1 (fun _ a => a.key)]
      simp [fullOrHalf,Arm.key,unmarked]
    · exact (lt_irrefl _ p).elim

/-- The endpoint potentials remove the full shared seam and terminal
attachment. On a core slot the remaining fee is exactly its own record. -/
theorem slot_correct {z : D.CenterSlot classify} (p : 0 < D.centerWeight M classify z) :
    let v := D.entryPotential (sleeve := sleeve) classify fee
    D.slotCost classify fee core z - (v (D.centerLeft classify z) + v (D.centerRight classify z)) =
      match z with | .inr (.inr (r,_,_)) => D.recordCost sleeve fee core r | _ => 0 := by
  rcases z with ⟨i,j⟩|⟨i,q⟩|⟨r,i,j⟩
  · change 0 < (if D.sideOf (D.entryEnd classify i) then 0 else _) at p
    split at p
    · exact (lt_irrefl _ p).elim
    · obtain ⟨h,eq⟩ := D.transfer_key M p
      change fee (D.bankSegment i).first.key - (fullOrHalf sleeve fee (D.bankSegment i).first.key +
        fullOrHalf sleeve fee (D.bankSegment j).first.key) = 0
      rw [D.entry_key classify i,D.entry_key classify j,← eq]
      simp only [fullOrHalf,Arm.key,h,if_true]
      ring
  · change 0 < (if q.val.1 = D.entryEnd classify i then _ else 0) at p
    split at p
    · rename_i eq
      have h := D.private_unmarked (good := good) classify q
      change 0 - (fullOrHalf sleeve fee (D.bankSegment i).first.key + -fee (D.liftedPort q.val.1).key) = 0
      rw [D.entry_key classify i,← eq,D.port_map q.val.1 (fun _ a => a.key)]
      simp [fullOrHalf,Arm.key,h]
    · exact (lt_irrefl _ p).elim
  · change 0 < D.localCenterWeight M classify r i j at p
    unfold localCenterWeight at p
    split at p
    · rename_i live
      have pair := (div_pos_iff_of_pos_right (D.core_mass classify live)).mp p
      have lp := pos_of_mul_pos_left pair (D.contact_nonneg M classify _ _)
      have rp := pos_of_mul_pos_right pair (D.contact_nonneg M classify _ _)
      have l := D.compensate_contact M classify fee lp
      have t := D.compensate_contact M classify fee rp
      simp only [slotCost,centerLeft,centerRight,recordCost]
      linarith
    · exact (lt_irrefl _ p).elim

theorem fragment_correct (i : D.CState classify) :
    D.fragmentCost classify fee core i + D.entryPotential (sleeve := sleeve) classify fee i -
      D.exitPotential (sleeve := sleeve) classify fee i =
        match i with | .inl j => D.recordCost sleeve fee core j.val.1 | .inr _ => 0 := by
  cases i with
  | inr p => simp [fragmentCost,entryPotential,exitPotential]
  | inl i =>
    let P := D.islandSegment i.val.1
    let k (s : Bool) := (D.port (D.endAt i.val.1 s)).key
    have first : (D.bankSegment i).first.key = k i.val.2.1 := D.entry_key classify i
    have last : (D.bankSegment i).last.key = k (!i.val.2.1) := by
      dsimp only [k]
      rw [← D.port_map (D.endAt i.val.1 (!i.val.2.1)) (fun _ a => a.key)]
      change ((P.orient i.val.2.1).last).key = (P.arm (!i.val.2.1)).key
      cases i.val.2.1 <;> rfl
    have flip (s : Bool) : fullOrHalf sleeve fee (k s) + fullOrHalf sleeve fee (k (!s)) =
        fullOrHalf sleeve fee (k false) + fullOrHalf sleeve fee (k true) := by
      cases s <;> simp [add_comm]
    have fold (z : Copies G) : fee z - (if sleeve z.1 then fee z / 2 else 0) =
        fullOrHalf sleeve fee z := by cases h : sleeve z.1 <;> simp [h,fullOrHalf] <;> ring
    change core i.val.1 + fee (D.bankSegment i).last.key +
      fullOrHalf sleeve fee (D.bankSegment i).first.key -
        (if sleeve (D.bankSegment i).last.key.1 then fee (D.bankSegment i).last.key / 2 else 0) =
        core i.val.1 + fullOrHalf sleeve fee (k false) + fullOrHalf sleeve fee (k true)
    rw [first,last]
    have eq := flip i.val.2.1
    have f := fold (k (!i.val.2.1))
    linarith

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
