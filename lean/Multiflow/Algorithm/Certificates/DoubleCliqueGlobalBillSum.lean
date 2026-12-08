import Multiflow.Algorithm.Recursion.DoubleCliqueGlobalBillSlots
import Multiflow.Algorithm.Certificates.DoubleCliqueGlobalBill
import Multiflow.Center.Configuration.DoubleCliqueCenterEntrancesTotal

/-! Sum the corrected physical slot and branch charges once per native
stock record. The resulting edge measures give the original capacity and
the red sleeve share. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing
open scoped Classical
set_option maxHeartbeats 700000
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
  (terminal : D.TerminalLinks (sleeve := sleeve) classify)

include crossings complete in
private theorem weighted_local (r : D.Record) (cost : ℝ) :
    (∑ i, ∑ j, D.localCenterWeight M classify r i j * cost) =
      if coreRecord (D.chosenKind classify r) then D.recordMass r * cost else 0 := by
  simp only [← Finset.sum_mul,D.localCenterWeight_left M classify crossings complete]
  by_cases h : coreRecord (D.chosenKind classify r) = true
  · simp only [h,if_true,D.contact_sum M classify crossings complete h]
  · simp [h]

private theorem bank_coverage (nn : ∀ r : D.Record, 0 ≤ D.recordMass r) (r : D.Record) (cost : ℝ) :
    (if coreRecord (D.chosenKind classify r) then D.recordMass r * cost else 0) +
    (if ∃ i : D.CBank classify, i.val.1 = r then D.recordMass r * cost else 0) =
      D.recordMass r * cost := by
  by_cases pos : 0 < D.recordMass r
  · obtain ⟨k,hk,_⟩ := D.chosenKind_valid classify r pos
    cases k with
    | bank flip b s =>
      have existsBank : ∃ i : D.CBank classify, i.val.1 = r := ⟨⟨⟨r,flip,b,s⟩,hk⟩,rfl⟩
      simp [hk,coreRecord,existsBank]
    | neutral b s t =>
      have no : ¬ ∃ i : D.CBank classify, i.val.1 = r := by
        rintro ⟨i,rfl⟩
        rw [i.property] at hk
        cases hk
      simp [hk,coreRecord,no]
    | cross a d =>
      have no : ¬ ∃ i : D.CBank classify, i.val.1 = r := by
        rintro ⟨i,rfl⟩
        rw [i.property] at hk
        cases hk
      simp [hk,coreRecord,no]
  · simp [le_antisymm (not_lt.mp pos) (nn r)]

private theorem aggregate_bank (f : D.Record → ℝ) :
    (∑ i : D.CBank classify, f i.val.1) = ∑ r, if ∃ i : D.CBank classify, i.val.1 = r then f r else 0 := by
  have h := sum_end_image (fun i : D.CBank classify => (i.val.1 : D.Record))
    (D.bankState_record_injective (kind := D.chosenKind classify)) f
  rw [h]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : ∃ i : D.CBank classify, i.val.1 = r
  · simp only [hr,if_true]
  · simp only [hr,if_false]

include crossings complete terminal in
/-- The native list of weighted centers and all of its banks pay exactly
one corrected fee for every positive local stock record. -/
theorem slots_cost_records (nn : ∀ r : D.Record, 0 ≤ D.recordMass r)
    (fee : Copies G → ℝ) (core : D.Record → ℝ) :
    (∑ z, D.centerWeight M classify z * D.slotCost classify fee core z) +
      (∑ i, D.extendedMass i * D.fragmentCost classify fee core i) =
      ∑ r : D.Record, D.recordMass r * D.recordCost sleeve fee core r := by
  let W := D.centerWeight M classify
  let R := D.recordCost sleeve fee core
  let costs (z : D.CenterSlot classify) := match z with
    | .inr (.inr (r,_,_)) => R r | _ => 0
  let branch (s : D.CState classify) := match s with
    | .inl i => R i.val.1 | .inr _ => 0
  let V := D.entryPotential (sleeve := sleeve) classify fee
  let E := D.exitPotential (sleeve := sleeve) classify fee
  have correction (z : D.CenterSlot classify) :
      W z * (D.slotCost classify fee core z - (V (D.centerLeft classify z) + V (D.centerRight classify z))) =
        W z * costs z := by
    by_cases h : 0 < W z
    · apply congrArg (W z * ·)
      have eq := D.slot_correct M classify fee core h
      rcases z with ⟨i,j⟩|⟨i,q⟩|⟨r,i,j⟩ <;> exact eq
    · have eq : W z = 0 := le_antisymm (not_lt.mp h) (D.centerWeight_nonneg M classify z)
      simp [eq]
  rw [D.correct_center_costs M classify crossings terminal _ _ W _ _ fee (D.center_entrances M classify crossings complete)]
  change (∑ z, W z * (D.slotCost classify fee core z - (V (D.centerLeft classify z) + V (D.centerRight classify z)))) +
    (∑ i, D.extendedMass i * (D.fragmentCost classify fee core i + V i - E i)) = _
  simp_rw [correction,show ∀ i, D.fragmentCost classify fee core i + V i - E i = branch i
    from D.fragment_correct (sleeve := sleeve) classify fee core]
  have centers : (∑ z, W z * costs z) = ∑ r, if coreRecord (D.chosenKind classify r) then D.recordMass r * R r else 0 := by
    rw [Fintype.sum_sum_type]
    conv_lhs => rhs; rw [Fintype.sum_sum_type]
    simp only [W,costs,centerWeight,mul_zero,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun r _ => D.weighted_local M classify crossings complete r _)
  have banks : (∑ i : D.CState classify, D.extendedMass i * branch i) =
      ∑ r, if ∃ i : D.CBank classify, i.val.1 = r then D.recordMass r * R r else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [extendedMass,branch,mul_zero,Finset.sum_const_zero,add_zero]
    exact D.aggregate_bank classify (fun r => D.recordMass r * R r)
  rw [centers,banks,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => D.bank_coverage classify nn r _)

private theorem key_at (r : D.Record) (side : Bool) :
    (D.port (D.endAt r side)).key = ((D.islandSegment r).arm side).key :=
  (D.port_map (D.endAt r side) (fun _ a => a.key)).symm

private theorem arm_edge {U : Finset (Fin G.nV)} (a : Arm G U) (e : Fin G.nE)
    (mask : Fin G.nE → Bool) :
    fullOrHalf mask (fun z => if z.1 = e then 1 else 0) a.key =
      armFee mask (fun f => ((if f = e then 1 else 0 : ℕ) : ℝ)) a := by
  by_cases eq : a.edge = e
  · subst e; cases h : mask a.edge <;> simp [fullOrHalf,armFee,Arm.key,h]
  · cases h : mask a.edge <;> simp [fullOrHalf,armFee,Arm.key,h,eq]

/-- The uncolored indicator on a physical edge yields the native budget. -/
theorem records_edge {sleeve : Fin G.nE → Bool}
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e) (e : Fin G.nE) :
    (∑ r : D.Record, D.recordMass r * D.recordCost sleeve
      (fun z => if z.1 = e then 1 else 0)
      (fun q => ((D.islandSegment q).core.original.price (fun f => if f = e then 1 else 0) : ℝ)) r) =
      D.physicalBill sleeve e := by
  rw [D.physicalBill_records good]
  apply Fintype.sum_congr
  intro r
  apply congrArg (D.recordMass r * ·)
  simp only [recordCost,recordFee,D.key_at,Segment.arm,arm_edge]

/-- On a paid edge, the original charge of a particular color counts
the two local endpoints at half weight. Internal walks cannot use it. -/
theorem records_copy (k : Key (G := G) sleeve)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e) :
    (∑ r : D.Record, D.recordMass r * D.recordCost sleeve
      (fun z => if z = k.val then 1 else 0) (fun _ => 0) r) = D.physicalCopyBill sleeve k.val := by
  unfold physicalCopyBill
  rw [if_pos k.property,Finset.sum_div,Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro U
  rw [copyUse,Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  let r : D.Record := ⟨U,i⟩
  let P := D.nativeSegment r
  have bound : ¬ ((G.edge k.val.1).1 ∈ U.val ∧ (G.edge k.val.1).2 ∈ U.val) := by
    rintro ⟨l,t⟩
    have zero := zero_of_internal_edge G c (baseVertex U) k.val.1 ((baseVertex_eq U).le l) ((baseVertex_eq U).le t)
    exact (good _ k.property).2.ne' zero
  have count := P.count_at_boundary k.val bound
  change D.recordMass r * _ = ((P.keys.count k.val : ℝ) * D.recordMass r) / 2
  rw [count]
  change D.recordMass r * (0 + fullOrHalf sleeve _ P.first.key + fullOrHalf sleeve _ P.last.key) = _
  have eval (a : Copies G) : fullOrHalf sleeve (fun z => if z = k.val then 1 else 0) a =
      if a = k.val then 1/2 else 0 := by
    by_cases h : a = k.val
    · subst a; simp [fullOrHalf,k.property]
    · cases s : sleeve a.1 <;> simp [fullOrHalf,h,s]
  simp only [eval,zero_add,Segment.armCount,List.count_cons,List.count_nil]
  by_cases h : P.first.key = k.val <;> by_cases j : P.last.key = k.val <;>
    simp [h,j,beq_iff_eq] <;> ring

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
