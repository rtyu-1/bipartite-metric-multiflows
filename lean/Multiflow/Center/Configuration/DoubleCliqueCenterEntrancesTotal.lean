import Multiflow.Center.Configuration.DoubleCliqueCenterEntrancesSources

/-! Fold the finite center list and its two endpoint incidences into the
original source of each bank state, including every private terminal arm. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
set_option maxHeartbeats 700000

local macro "center_slice_left " s:term : tactic =>
  `(tactic| (rw [Finset.sum_eq_single $s]
             · simp
             · intro j _ ne
               simp [ne]
             · simp))
local macro "center_slice_right " s:term : tactic =>
  `(tactic| (apply Finset.sum_congr rfl
             intro i _
             rw [Finset.sum_eq_single $s]
             · simp
             · intro j _ ne
               simp [ne]
             · simp))

private theorem slice_any {I : Type*} [Fintype I] (w : I → ℝ)
    (s : I) (d : ∀ i, Decidable (i = s)) :
    (∑ i, @ite ℝ (i = s) (d i) (w i) 0) = w s := by
  classical
  rw [Finset.sum_eq_single s]
  · exact if_pos rfl
  · intro j _ ne
    exact if_neg ne
  · simp

private theorem left_incidence_any {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (s : I) (d : ∀ i, Decidable (i = s)) :
    (∑ i, ∑ j, @ite ℝ (i = s) (d i) (w i j) 0) = ∑ j, w s j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact slice_any (fun i => w i j) s d

private theorem right_incidence_any {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (s : J) (d : ∀ j, Decidable (j = s)) :
    (∑ i, ∑ j, @ite ℝ (j = s) (d j) (w i j) 0) = ∑ i, w i s := by
  apply Finset.sum_congr rfl
  intro i _
  exact slice_any (w i) s d

private theorem left_incidence {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (w : I → J → ℝ) (s : I) : (∑ i, ∑ j, if i = s then w i j else 0) = ∑ j, w s j := by
  rw [Finset.sum_comm]
  simp

private theorem right_incidence {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℝ) (s : J) : (∑ i, ∑ j, if j = s then w i j else 0) = ∑ i, w i s := by simp

theorem localCenter_endpoints (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (s : D.CState classify) :
    (∑ z : D.Record × D.CState classify × D.CState classify,
      ((if z.2.1 = s then D.localCenterWeight M classify z.1 z.2.1 z.2.2 else 0) +
       (if z.2.2 = s then D.localCenterWeight M classify z.1 z.2.1 z.2.2 else 0))) =
    ∑ a : D.End, if coreRecord (D.chosenKind classify (D.recordOf a)) then
      D.contact M classify a s else 0 := by
  rw [D.sum_at_ends]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply Eq.trans _ (D.localCenterWeight_left M classify crossings complete r s)
    center_slice_left s
  · apply Eq.trans _ (D.localCenterWeight_right M classify crossings complete r s)
    center_slice_right s

theorem localCenterWeight_total (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (r : D.Record) :
    (∑ i, ∑ j, D.localCenterWeight M classify r i j) =
      if coreRecord (D.chosenKind classify r) then D.recordMass r else 0 := by
  by_cases h : coreRecord (D.chosenKind classify r) = true
  · simp only [D.localCenterWeight_left M classify crossings complete,h,if_true]
    exact D.contact_sum M classify crossings complete h false
  · simp [D.localCenterWeight_left M classify crossings complete,h]

theorem seam_bank_incidence (s : D.CBank classify) :
    (∑ z : D.CBank classify × D.CBank classify,
      ((if z.1 = s then D.seamWeight M classify z.1 z.2 else 0) +
       (if z.2 = s then D.seamWeight M classify z.1 z.2 else 0))) =
    ∑ i, D.endTraffic M (D.entryEnd classify i) (D.entryEnd classify s) := by
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib]
  calc
    _ = (∑ j, D.seamWeight M classify s j) + ∑ j, D.seamWeight M classify j s := by
      apply congrArg₂ (· + ·)
      · center_slice_left s
      · center_slice_right s
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => D.seamWeight_add_swap M classify s j)

include good in
private theorem terminal_to_bank (complete : D.MaskComplete sleeve) (i : D.CBank classify) :
    (∑ q : D.CPrivate classify, D.terminalWeight classify i q) =
    if sleeve (D.port (D.entryEnd classify i)).edge then 0 else D.recordMass i.val.1 := by
  by_cases marked : sleeve (D.port (D.entryEnd classify i)).edge = true
  · rw [if_pos marked]
    apply Finset.sum_eq_zero
    intro q _
    apply if_neg
    intro eq
    rw [← eq,D.private_unmarked classify (good := good) q] at marked
    contradiction
  · rw [if_neg marked]
    obtain ⟨q,hq⟩ := D.private_match classify (a := D.entryEnd classify i) (D.bankMass_positive classify i)
      (by change privateSide i.val.2.1 (D.chosenKind classify i.val.1) = true; simp [i.property,privateSide])
      (complete _ (Bool.eq_false_iff.mpr marked))
    have eq (p : D.CPrivate classify) : p.val.1 = D.entryEnd classify i ↔ p = q :=
      ⟨fun h => D.privateEnd_inj classify (h.trans hq.symm),fun h => h ▸ hq⟩
    simp [terminalWeight,eq]

theorem bank_center_entrances (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (i : D.CBank classify) :
    RealSewing.entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) (.inl i) =
      D.extendedSource M classify (.inl i) := by
  classical
  unfold RealSewing.entrances
  simp only [Fintype.sum_sum_type,centerLeft,centerRight,centerWeight,Sum.inl.injEq,reduceCtorEq,if_false,add_zero]
  rw [D.seam_bank_incidence M classify]
  simp only [Fintype.sum_prod_type]
  have l := D.localCenter_endpoints M classify crossings complete (.inl i)
  simp only [Fintype.sum_prod_type] at l
  rw [l]
  let tail := ∑ a : D.End, if coreRecord (D.chosenKind classify (D.recordOf a)) then
    D.contact M classify a (.inl i) else 0
  let seq := ∑ j : D.CBank classify, D.endTraffic M (D.entryEnd classify j) (D.entryEnd classify i)
  trans seq + ((if sleeve (D.port (D.entryEnd classify i)).edge then 0 else D.recordMass i.val.1) + tail)
  · apply congrArg (fun k => seq + (k + tail))
    apply Eq.trans _ (D.terminal_to_bank classify (good := good) complete i)
    center_slice_left i
  dsimp only [seq,tail]
  change _ = D.bankSource M classify i
  by_cases marked : sleeve (D.port (D.entryEnd classify i)).edge = true
  · rw [if_pos marked,D.marked_bank_source M classify i marked,zero_add]
    rfl
  · have clear (a : D.End) : D.endTraffic M a (D.entryEnd classify i) = 0 := by
      unfold endTraffic
      split <;> simp [marked]
    have term : D.bankSource M classify i = D.recordMass i.val.1 := if_neg marked
    rw [term,if_neg marked]
    simp only [contact,clear,ite_self,Finset.sum_const_zero,zero_add,add_zero]

private theorem core_private_column (q : D.CPrivate classify) :
    (∑ a : D.End, if coreRecord (D.chosenKind classify (D.recordOf a)) then
      D.contact M classify a (.inr q) else 0) =
    if coreRecord (D.chosenKind classify (D.recordOf q.val.1)) then D.mass q.val.1 else 0 := by
  rw [Finset.sum_eq_single q.val.1]
  · simp [contact]
  · intro a _ ne
    simp [contact,Ne.symm ne]
  · simp

private theorem private_dispatch (q : D.CPrivate classify) :
    (∑ i : D.CBank classify, D.terminalWeight classify i q) +
      (if coreRecord (D.chosenKind classify (D.recordOf q.val.1)) then D.mass q.val.1 else 0) = D.mass q.val.1 := by
  obtain ⟨k,hk,_⟩ := D.chosenKind_valid classify (D.recordOf q.val.1) q.property.1
  have eligible := q.property.2.1
  rw [hk] at eligible ⊢
  cases k with
  | bank f color t =>
    have side : q.val.1.2.2 = f := by simpa [privateSide] using eligible
    let i : D.CBank classify := ⟨(D.recordOf q.val.1,f,color,t),hk⟩
    have eq : D.entryEnd classify i = q.val.1 := by
      change D.endAt (D.recordOf q.val.1) f = q.val.1
      rw [← side]
      rfl
    have eq' (j : D.CBank classify) : q.val.1 = D.entryEnd classify j ↔ j = i :=
      ⟨fun h => D.entryEnd_inj classify (h.symm.trans eq.symm),fun h => h ▸ eq.symm⟩
    simp only [coreRecord,Bool.false_eq_true,if_false,add_zero]
    rw [Finset.sum_eq_single i]
    · exact if_pos eq.symm
    · intro j _ ne
      exact if_neg (fun h => ne ((eq' j).mp h))
    · simp
  | neutral b s t =>
    have no (j : D.CBank classify) : q.val.1 ≠ D.entryEnd classify j := by
      intro he
      have tags := j.property
      change D.chosenKind classify (D.recordOf (D.entryEnd classify j)) = _ at tags
      rw [← he,hk] at tags
      cases tags
    simp [terminalWeight,no,coreRecord]
  | cross a b =>
    have no (j : D.CBank classify) : q.val.1 ≠ D.entryEnd classify j := by
      intro he
      have tags := j.property
      change D.chosenKind classify (D.recordOf (D.entryEnd classify j)) = _ at tags
      rw [← he,hk] at tags
      cases tags
    simp [terminalWeight,no,coreRecord]

theorem private_center_entrances (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (q : D.CPrivate classify) :
    RealSewing.entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) (.inr q) =
      D.extendedSource M classify (.inr q) := by
  classical
  unfold RealSewing.entrances
  simp only [Fintype.sum_sum_type,centerLeft,centerRight,centerWeight,Sum.inr.injEq,reduceCtorEq,
    if_false,zero_add,Finset.sum_const_zero]
  have l := D.localCenter_endpoints M classify crossings complete (.inr q)
  rw [l,D.core_private_column]
  simp only [Fintype.sum_prod_type,right_incidence]
  exact D.private_dispatch classify q

theorem center_entrances (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (s : D.CState classify) :
    RealSewing.entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) s =
      D.extendedSource M classify s := by
  cases s with
  | inl i => exact D.bank_center_entrances M classify crossings complete i
  | inr q => exact D.private_center_entrances M classify crossings complete q

/-- Dropping zero-weight slots leaves only centers admitting a physical
realization. Both bank and private-terminal marginals are preserved. -/
theorem positive_center_entrances (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (s : D.CState classify) :
    let P := {j : D.CenterSlot classify // 0 < D.centerWeight M classify j}
    RealSewing.entrances (fun j : P => D.centerLeft classify j.val)
      (fun j : P => D.centerRight classify j.val) (fun j : P => D.centerWeight M classify j.val) s =
      D.extendedSource M classify s := by
  classical
  dsimp only
  rw [← D.center_entrances M classify crossings complete s]
  unfold RealSewing.entrances
  let w (j : D.CenterSlot classify) : ℝ :=
    (if D.centerLeft classify j = s then D.centerWeight M classify j else 0) +
    (if D.centerRight classify j = s then D.centerWeight M classify j else 0)
  let P := {j : D.CenterSlot classify // 0 < D.centerWeight M classify j}
  have mid := sum_end_extend (fun j : P => j.val) Subtype.val_injective w (fun j outside => by
    have zero : D.centerWeight M classify j = 0 := by
      apply le_antisymm _ (D.centerWeight_nonneg M classify j)
      exact le_of_not_gt (fun pos => outside ⟨j,pos⟩ rfl)
    simp [w,zero])
  apply Eq.trans _ (mid.trans _)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hl : D.centerLeft classify j.val = s <;> by_cases hr : D.centerRight classify j.val = s <;>
      simp [w,hl,hr]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hl : D.centerLeft classify j = s <;> by_cases hr : D.centerRight classify j = s <;>
      simp [w,hl,hr]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
