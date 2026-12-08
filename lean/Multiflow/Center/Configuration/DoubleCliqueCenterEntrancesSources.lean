import Multiflow.Center.Configuration.DoubleCliqueCenterEntrancesContacts

/-! At a bank entrance the unassigned incoming column consists exactly
of other bank entrances and of the two contacts of each central record. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
set_option maxHeartbeats 500000
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

theorem sum_at_ends (F : D.End → ℝ) :
    (∑ a, F a) = ∑ r : D.Record, (F (D.endAt r false) + F (D.endAt r true)) := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool,endAt,add_comm]

private theorem endAt_record (a : D.End) : D.endAt (D.recordOf a) a.2.2 = a := rfl

private theorem entry_iff (a : D.End) :
    (∃ i : D.CBank classify, D.entryEnd classify i = a) ↔
      ∃ blue s, D.chosenKind classify (D.recordOf a) = some (.bank a.2.2 blue s) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,i.property⟩
  · rintro ⟨blue,s,h⟩
    exact ⟨⟨(D.recordOf a,a.2.2,blue,s),h⟩,rfl⟩

theorem seamWeight_add_swap (i j : D.CBank classify) :
    D.seamWeight M classify i j + D.seamWeight M classify j i =
      D.endTraffic M (D.entryEnd classify j) (D.entryEnd classify i) := by
  rw [seamWeight,seamWeight,D.endTraffic_symmetric M (D.entryEnd classify i) (D.entryEnd classify j)]
  by_cases h : 0 < D.endTraffic M (D.entryEnd classify j) (D.entryEnd classify i)
  · have ne := D.endTraffic_opposite M h
    cases a : D.sideOf (D.entryEnd classify i) <;> cases b : D.sideOf (D.entryEnd classify j) <;> simp_all
  · have z := le_antisymm (le_of_not_gt h) (D.endTraffic_nonneg M _ _)
    simp [z]

private theorem side_entry_iff (a : D.End) :
    selectedSide false (D.chosenKind classify (D.recordOf a)) = some a.2.2 ↔
      ∃ i : D.CBank classify, D.entryEnd classify i = a := by
  rw [D.entry_iff classify]
  cases h : D.chosenKind classify (D.recordOf a) with
  | none => simp [selectedSide]
  | some k => cases k <;> simp [selectedSide]

private theorem outgoing_partition (a : D.MarkedEnd sleeve) (b : D.End)
    (positive : 0 < D.endTraffic M a.val b) :
    (if D.bankOwner (D.chosenKind classify) true a = none then D.endTraffic M a.val b else 0) =
      (if selectedSide false (D.chosenKind classify (D.recordOf a.val)) = some a.val.2.2 then D.endTraffic M a.val b else 0) +
      (if coreRecord (D.chosenKind classify (D.recordOf a.val)) then D.endTraffic M a.val b else 0) := by
  obtain ⟨ha,hb,p⟩ := D.endTraffic_positive M positive
  have mass := lt_of_lt_of_le p ((M.traffic_symmetric ⟨a.val,ha⟩ ⟨b,hb⟩).trans_le
    (M.traffic_le_mass ⟨b,hb⟩ ⟨a.val,ha⟩))
  obtain ⟨k,tag,_⟩ := D.chosenKind_valid classify (D.recordOf a.val) mass
  cases k with
  | bank f blue s =>
    cases f <;> cases h : a.val.2.2 <;> simp [coreRecord,bankOwner,tag,selectedSide,h]
  | neutral _ _ _ => simp [bankOwner,tag,coreRecord,selectedSide]
  | cross _ _ => simp [bankOwner,tag,coreRecord,selectedSide]

private theorem sum_over_marked (W : D.End → ℝ)
    (vanish : ∀ a, sleeve (D.port a).edge = false → W a = 0) :
    (∑ a : D.MarkedEnd sleeve, W a.val) = ∑ a, W a := by
  apply sum_end_extend _ Subtype.val_injective
  intro a miss
  apply vanish
  cases aeq : sleeve (D.port a).edge
  · rfl
  · exact (miss ⟨a,aeq⟩ rfl).elim

theorem marked_bank_source (i : D.CBank classify)
    (marked : sleeve (D.port (D.entryEnd classify i)).edge = true) :
    D.bankSource M classify i =
      (∑ j : D.CBank classify, D.endTraffic M (D.entryEnd classify j) (D.entryEnd classify i)) +
      ∑ a : D.End, if coreRecord (D.chosenKind classify (D.recordOf a)) then
        D.endTraffic M a (D.entryEnd classify i) else 0 := by
  classical
  let b : D.MarkedEnd sleeve := ⟨D.entryEnd classify i,marked⟩
  have owns (a : D.MarkedEnd sleeve) : D.bankOwner (D.chosenKind classify) false a = some i.val.1 ↔ a = b := by
    rw [D.owner_at _ false a _ i.val.2.1 (by simp [i.property,selectedSide])]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  let entry (a : D.End) : ℝ :=
    if selectedSide false (D.chosenKind classify (D.recordOf a)) = some a.2.2 then D.endTraffic M a b.val else 0
  let core (a : D.End) : ℝ := if coreRecord (D.chosenKind classify (D.recordOf a)) then D.endTraffic M a b.val else 0
  have part (a : D.MarkedEnd sleeve) :
      (if D.bankOwner (D.chosenKind classify) true a = none then M.traffic a b else 0) = entry a.val + core a.val := by
    have value : D.endTraffic M a.val b.val = M.traffic a b := by simp [endTraffic,a.property,b.property]
    rw [← value]
    by_cases p : 0 < D.endTraffic M a.val b.val
    · exact D.outgoing_partition M classify a b.val p
    · have zero := le_antisymm (le_of_not_gt p) (D.endTraffic_nonneg M _ _)
      simp [entry,core,zero]
  unfold bankSource
  change (if sleeve (D.port (D.entryEnd classify i)).edge then _ else _) = _
  rw [if_pos marked]
  simp only [SleeveMatching.centerInput,owns,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    SleeveMatching.fromCenter,part,Finset.sum_add_distrib]
  rw [D.sum_over_marked entry (fun a h => by simp [entry,endTraffic,h]),
    D.sum_over_marked core (fun a h => by simp [core,endTraffic,h])]
  have elim : (∑ i, entry (D.entryEnd classify i)) = ∑ a, entry a :=
    sum_end_extend (D.entryEnd classify) (D.entryEnd_inj classify) entry
      (fun a out => if_neg (fun p => by obtain ⟨j,e⟩ := (D.side_entry_iff classify a).mp p; exact out j e))
  have val (j : D.CBank classify) : entry (D.entryEnd classify j) = D.endTraffic M (D.entryEnd classify j) b.val :=
    if_pos ((D.side_entry_iff classify _).mpr ⟨j,rfl⟩)
  rw [← elim]
  simp_rw [val]
  rfl

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
