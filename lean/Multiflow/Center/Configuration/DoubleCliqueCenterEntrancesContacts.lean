import Multiflow.Center.Configuration.DoubleCliqueCenterEntrances

/-! The contact marginals at a positive neutral or pure cross record are
its native mass. In particular, putting its two ends together requires
no assumption on the endpoint distributions or on their labels. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
set_option maxHeartbeats 800000
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

theorem sum_end_image {A E : Type*} [Fintype A] [Fintype E] (f : A → E)
    (inj : Function.Injective f) (w : E → ℝ) :
    (∑ i, w (f i)) = ∑ e, if ∃ i, f i = e then w e else 0 := by
  classical
  let emb : A ↪ E := ⟨f,inj⟩
  change (∑ i, w (emb i)) = _
  rw [← Finset.sum_map,← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp [emb]

theorem sum_end_extend {A E : Type*} [Fintype A] [Fintype E] (f : A → E)
    (inj : Function.Injective f) (w : E → ℝ) (outside : ∀ e, (∀ i, f i ≠ e) → w e = 0) :
    (∑ i, w (f i)) = ∑ e, w e := by
  classical
  let emb : A ↪ E := ⟨f,inj⟩
  change (∑ i, w (emb i)) = _
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  exact outside e (fun i eq => he (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩))

abbrev MaskComplete (sleeve : Fin G.nE → Bool) : Prop :=
  ∀ a : D.End, sleeve (D.port a).edge = false → ∃ t, (D.port a).outside = G.terminal t

theorem priced_complete : D.MaskComplete (pricedSleeve c) := by
  intro a h
  let A := D.liftedPort a
  have edge : A.edge = (D.port a).edge := D.port_map a (fun _ p => p.edge)
  obtain ⟨t,ht⟩ := A.terminal_of_unmarked ((congrArg _ edge).trans h)
  exact ⟨t,(D.port_map a (fun _ p => p.outside)).symm.trans ht⟩

theorem endTraffic_marked_row (a : D.End) (h : sleeve (D.port a).edge = true) :
    ∑ b, D.endTraffic M a b = D.mass a := by
  have eq := sum_end_extend (fun b : D.MarkedEnd sleeve => b.val) Subtype.val_injective (D.endTraffic M a)
    (fun b miss => by
      by_cases hb : sleeve (D.port b).edge = true
      · exact (miss ⟨b,hb⟩ rfl).elim
      · simp [endTraffic,h,hb])
  rw [← eq,← M.traffic_row (⟨a,h⟩ : D.MarkedEnd sleeve)]
  apply Finset.sum_congr rfl
  intro b _
  simp [endTraffic,h,b.property]

theorem private_match {a : D.End} (h : 0 < D.mass a)
    (eligible : privateSide a.2.2 (D.chosenKind classify (D.recordOf a)) = true)
    (ends : ∃ t, (D.port a).outside = G.terminal t) : ∃ p : D.CPrivate classify, p.val.1 = a := by
  obtain ⟨t,ht⟩ := ends
  exact ⟨⟨⟨a,t⟩,h,eligible,ht⟩,rfl⟩

theorem core_eligible {r : D.Record} (h : coreRecord (D.chosenKind classify r) = true)
    (side : Bool) : privateSide side (D.chosenKind classify r) = true := by
  cases eq : D.chosenKind classify r with
  | none => simp [eq,coreRecord] at h
  | some k => cases k <;> simp_all [coreRecord,privateSide]

include good in
theorem core_partner (crossings : D.HasCrossings sleeve) {r : D.Record}
    (hc : coreRecord (D.chosenKind classify r) = true) (side : Bool) {j : D.End}
    (p : 0 < D.endTraffic M (D.endAt r side) j) : ∃ i : D.CBank classify, D.entryEnd classify i = j := by
  obtain ⟨ma,mb,flow⟩ := D.endTraffic_positive M p
  let a : D.MarkedEnd sleeve := ⟨D.endAt r side,ma⟩
  let b : D.MarkedEnd sleeve := ⟨j,mb⟩
  obtain ⟨k,tag,valid⟩ := D.chosenKind_valid classify r (D.core_mass classify hc)
  cases k with
  | bank _ _ _ => simp [tag,coreRecord] at hc
  | neutral blue s t =>
    let d := D.matched_neutral_contact M classify crossings r tag side a b rfl flow
    exact ⟨d.bank,((D.owner_at _ false b d.bank.val.1 d.bank.val.2.1
      (by simp [d.bank.property,selectedSide])).mp d.entry).symm⟩
  | cross v w =>
    obtain ⟨_,_,left,right⟩ := valid
    have outside : ∃ t, (D.port (D.endAt r side)).outside = G.terminal t := by
      rw [← D.port_map (D.endAt r side) (fun _ u => u.outside)]
      cases side <;> first | exact ⟨_,left⟩ | exact ⟨_,right⟩
    obtain ⟨t,ht⟩ := outside
    have pr := D.private_match classify (a := D.endAt r side) (D.core_mass classify hc)
      (D.core_eligible classify hc side) ⟨t,ht⟩
    obtain ⟨q,hq⟩ := pr
    rw [← hq,D.private_unmarked classify (good := good) q] at ma
    contradiction

theorem contact_sum (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    {r : D.Record} (hc : coreRecord (D.chosenKind classify r) = true) (side : Bool) :
    (∑ i, D.contact M classify (D.endAt r side) i) = D.recordMass r := by
  classical
  let a := D.endAt r side
  rw [Fintype.sum_sum_type]
  change (∑ i : D.CBank classify, D.endTraffic M a (D.entryEnd classify i)) +
    (∑ p : D.CPrivate classify, if p.val.1 = a then D.mass a else 0) = D.mass a
  by_cases marked : sleeve (D.port a).edge = true
  · have live (e) : (if ∃ i, D.entryEnd classify i = e then D.endTraffic M a e else 0) = D.endTraffic M a e := by
      split_ifs with has
      · rfl
      · apply le_antisymm (D.endTraffic_nonneg M _ _)
        exact le_of_not_gt (fun p => has (D.core_partner M classify crossings hc side p))
    have dead (p : D.CPrivate classify) : p.val.1 ≠ a := by
      intro eq
      rw [← eq,D.private_unmarked classify (good := good) p] at marked
      contradiction
    have bank := sum_end_extend (D.entryEnd classify) (D.entryEnd_inj classify) (D.endTraffic M a)
      (fun e miss => le_antisymm (le_of_not_gt (fun p => by
        obtain ⟨i,hi⟩ := D.core_partner M classify crossings hc side p
        exact miss i hi)) (D.endTraffic_nonneg M _ _))
    have priv : (∑ p : D.CPrivate classify, if p.val.1 = a then D.mass a else 0) = 0 :=
      Finset.sum_eq_zero (fun p _ => if_neg (dead p))
    exact (congrArg₂ (· + ·) bank priv).trans ((add_zero _).trans (D.endTraffic_marked_row M a marked))
  · have off : sleeve (D.port a).edge = false := Bool.eq_false_iff.mpr marked
    obtain ⟨p,hp⟩ := D.private_match classify (a := a) (D.core_mass classify hc)
      (D.core_eligible classify hc side) (complete a off)
    have eq (q : D.CPrivate classify) : q.val.1 = a ↔ q = p :=
      ⟨fun h => D.privateEnd_inj classify (h.trans hp.symm),fun h => h ▸ hp⟩
    simp [endTraffic,off,eq]

theorem localCenterWeight_left (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (r : D.Record) (i : D.CState classify) :
    (∑ j, D.localCenterWeight M classify r i j) =
      if coreRecord (D.chosenKind classify r) then D.contact M classify (D.endAt r false) i else 0 := by
  by_cases h : coreRecord (D.chosenKind classify r) = true
  · simp only [localCenterWeight,h,if_true,← Finset.sum_div,← Finset.mul_sum,
      D.contact_sum M classify crossings complete h true,mul_div_cancel_right₀ _ (D.core_mass classify h).ne']
  · simp [localCenterWeight,h]

theorem localCenterWeight_right (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
    (r : D.Record) (j : D.CState classify) :
    (∑ i, D.localCenterWeight M classify r i j) =
      if coreRecord (D.chosenKind classify r) then D.contact M classify (D.endAt r true) j else 0 := by
  by_cases h : coreRecord (D.chosenKind classify r) = true
  · simp only [localCenterWeight,h,if_true,← Finset.sum_div,← Finset.sum_mul,
      D.contact_sum M classify crossings complete h false,mul_comm (D.recordMass r),
      mul_div_cancel_right₀ _ (D.core_mass classify h).ne']
  · simp [localCenterWeight,h]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
