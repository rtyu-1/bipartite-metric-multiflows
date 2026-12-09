import Multiflow.Center.Configuration.DoubleCliqueExtendedCenters

/-! A local neutral or cross-color occurrence contributes its interior
once, and only an exterior bank contributes a crossing edge. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry Sewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

private abbrev Ext := D.TerminalBankState (D.chosenKind classify)

def centerArmFee (i : Ext D classify) (e : Fin G.nE) (fee : Fin G.nE → ℕ) : ℕ :=
  match i with | .inl _ => fee e | .inr _ => 0

structure ExtendedNeutralEnd (r : D.Record) (side : Bool) (i : Ext D classify) (t : Terminal n m) where
  root : D.extendedRoot i = t
  link : CenterContact D.extendedSegment i ((D.islandSegment r).arm side)
  half : D.extendedHeight i + link.charge D.extendedSegment (cutLength c) = cutScale G c
  bill : ∀ fee, link.charge D.extendedSegment fee =
    D.centerArmFee classify i ((D.islandSegment r).arm side).edge fee

noncomputable def extendedNeutralEnd (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
    (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
    (r : D.Record) {blue : Bool} {s t : Terminal n m}
    (tag : D.chosenKind classify r = some (.neutral blue s t)) (side : Bool) (i : Ext D classify)
    (h : D.CenterEndContact M classify (D.endAt r side) i) :
    D.ExtendedNeutralEnd classify r side i (if side then t else s) := by
  classical
  let arm := (D.islandSegment r).arm side
  cases i with
  | inl bank =>
    choose a b ha hb pos using h
    let K := D.matched_neutral_contact M classify crossings r tag side a b ha pos
    have eq : K.bank = bank := D.bankState_record_injective (K.record.trans (congrArg D.recordOf hb))
    have same : (D.bankSegment bank).first.key = arm.key := eq ▸ K.same
    have sep : Disjoint (zeroComponent G c (D.bankBase bank)) (zeroComponent G c (baseVertex r.1)) :=
      eq ▸ K.disjoint
    refine ⟨eq ▸ K.root_eq,.across sep same,eq ▸ K.half,?_⟩
    exact fun fee => congrArg fee (congrArg Prod.fst same)
  | inr p =>
    change p.val.1 = D.endAt r side at h
    have term : arm.outside = G.terminal p.val.2 := D.private_terminal_at classify h
    obtain ⟨fc,lc,_,_,_,first,last⟩ := D.valid_of_tag classify tag
    have role : arm.role c arm.blue = some (.neutral (if side then t else s)) := by
      cases side <;> simp_all only [arm,Segment.arm,if_false,if_true,Bool.false_eq_true]
    have incident := arm.terminal_cases dual (original arm) term
    rw [role] at incident
    have same : arm.gate.val = (D.extendedSegment (.inr p)).first.gate.val :=
      (D.private_port_at classify h (fun _ a => a.gate.val)).symm
    let contact := neutralTerminalContact (c := c) D.extendedSegment D.extendedRoot arm same dual
      (original arm) term role
    refine ⟨incident.neutral_eq.1.symm,contact.val,contact.property,?_⟩
    intro fee
    rfl

noncomputable def extendedNeutralCenter (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
    (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
    (r : D.Record) {blue : Bool} {s t : Terminal n m}
    (tag : D.chosenKind classify r = some (.neutral blue s t)) (i j : Ext D classify)
    (hi : D.CenterEndContact M classify (D.endAt r false) i)
    (hj : D.CenterEndContact M classify (D.endAt r true) j) :
    D.RealizedMiddle classify i j (fun fee => D.centerArmFee classify i (D.islandSegment r).first.edge fee +
      (D.islandSegment r).core.original.price fee + D.centerArmFee classify j (D.islandSegment r).last.edge fee) := by
  let K := D.extendedNeutralEnd M classify crossings dual original r tag false i hi
  let L := D.extendedNeutralEnd M classify crossings dual original r tag true j hj
  have ri : D.extendedRoot i = s := K.root
  have rj : D.extendedRoot j = t := L.root
  obtain ⟨_,_,cs,ct,apart,_,_⟩ := D.valid_of_tag classify tag
  have reward : dist (D.extendedRoot i) (D.extendedRoot j) = 2 := by
    rw [ri,rj]
    cases s <;> cases t <;> simp_all [terminalBlue,dist]
  have len : D.extendedHeight i + (K.link.charge D.extendedSegment (cutLength c) +
      L.link.charge D.extendedSegment (cutLength c)) + D.extendedHeight j =
      cutScale G c * dist (D.extendedRoot i) (D.extendedRoot j) := by
    rw [reward]
    have := K.half
    have := L.half
    omega
  refine ⟨by rwa [ri,rj],centerOfContacts D.extendedSegment D.extendedHeight (D.islandSegment r) K.link L.link len,?_⟩
  intro fee
  rw [centerOfContacts_cost,K.bill,L.bill]
  rfl

private theorem private_of_terminal_contact (r : D.Record) (side : Bool) (i : Ext D classify)
    {t : Terminal n m} (term : ((D.islandSegment r).arm side).outside = G.terminal t)
    (h : D.CenterEndContact M classify (D.endAt r side) i) :
    ∃ p, i = .inr p ∧ p.val.1 = D.endAt r side ∧ p.val.2 = t := by
  cases i with
  | inl bank =>
    obtain ⟨a,_,ha,_,_⟩ := h
    have ord := (good _ a.property).1
    have terminal : (D.port a.val).outside = G.terminal t := by
      rw [ha,← D.port_map (D.endAt r side) (fun _ p => p.outside)]
      exact term
    rcases (D.port a.val).joins with e|e
    · have k := ord.2
      rw [e] at k
      exact (k t terminal).elim
    · have k := ord.1
      rw [e] at k
      exact (k t terminal).elim
  | inr p =>
    exact ⟨p,rfl,h,G.terminal_injective ((D.private_terminal_at classify h).symm.trans term)⟩

noncomputable def extendedCrossCenter (r : D.Record) {a : Fin n} {b : Fin m}
    (tag : D.chosenKind classify r = some (.cross a b)) (i j : Ext D classify)
    (hi : D.CenterEndContact M classify (D.endAt r false) i)
    (hj : D.CenterEndContact M classify (D.endAt r true) j) :
    D.RealizedMiddle classify i j (fun fee => D.centerArmFee classify i (D.islandSegment r).first.edge fee +
      (D.islandSegment r).core.original.price fee + D.centerArmFee classify j (D.islandSegment r).last.edge fee) := by
  classical
  apply Classical.choice
  let P := D.islandSegment r
  obtain ⟨pure,col,left,right⟩ := D.valid_of_tag classify tag
  obtain ⟨l,rfl,hl,tl⟩ := D.private_of_terminal_contact M classify r false i left hi
  obtain ⟨q,rfl,hq,tq⟩ := D.private_of_terminal_contact M classify r true j right hj
  have lands : owner P.first.blue a b ≠ owner P.last.blue a b ∧
      dist (owner P.first.blue a b) (owner P.last.blue a b) = 1 := by
    change P.first.blue ≠ P.last.blue at col
    cases fl : P.first.blue <;> cases fr : P.last.blue <;> simp_all [owner,dist]
  have gl := (D.private_port_at classify hl (fun _ u => u.gate.val)).symm
  have gr := (D.private_port_at classify hq (fun _ u => u.gate.val)).symm
  have height {p : D.PrivateArmState (D.chosenKind classify)} {side : Bool}
      (h : p.val.1 = D.endAt r side) (who : p.val.2 = owner (P.arm side).blue a b) :
      D.extendedHeight (.inr p) = (minimizers G c).card := by
    change rootHeight c p.val.2 (baseVertex p.val.1.1) = _
    rw [who,congrArg (fun u : D.End => baseVertex u.1) h]
    exact owner_height_at_pure c _ a b pure
  have len : D.extendedHeight (.inr l) + D.extendedHeight (.inr q) =
      cutScale G c * dist l.val.2 q.val.2 := by
    rw [height hl tl,height hq tq,tl,tq,lands.2,cutScale]
    omega
  refine ⟨⟨by change l.val.2 ≠ q.val.2; rw [tl,tq]; exact lands.1,.internal (baseVertex r.1) P gl gr len,?_⟩⟩
  intro fee
  simp [CenterRecord.walk,centerArmFee,P]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

