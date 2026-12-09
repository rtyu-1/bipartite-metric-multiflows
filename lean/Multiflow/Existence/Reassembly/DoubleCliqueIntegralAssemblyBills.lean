import Multiflow.Center.Configuration.DoubleCliqueExtendedCentersAssembly
import Multiflow.Algorithm.Recursion.DoubleCliqueGlobalBillSlots

/-! Identify the original assembled walks' fees with the physical
copy-indexed charges of every individual center and bank. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing Sewing
open scoped Classical
open private CoreWalk.positive_edge_free from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

noncomputable def coreCost (fee : Fin G.nE → ℕ) (r : D.Record) : ℝ :=
  (D.islandSegment r).core.original.price fee

theorem arm_key_at (r : D.Record) (b : Bool) :
    ((D.islandSegment r).arm b).key = (D.port (D.endAt r b)).key :=
  D.port_map (D.endAt r b) (fun _ arm => arm.key)

theorem slotCost_uncolored (fee : Fin G.nE → ℕ) (z : D.CenterSlot classify) :
    (D.centerFee classify fee z : ℝ) =
      D.slotCost classify (fun k => (fee k.1 : ℝ)) (D.coreCost fee) z := by
  rcases z with ⟨i,j⟩ | ⟨i,q⟩ | ⟨r,i,j⟩
  · rfl
  · simp [centerFee,slotCost]
  · have keyL := congrArg Prod.fst (D.arm_key_at r false)
    have keyR := congrArg Prod.fst (D.arm_key_at r true)
    change (D.islandSegment r).first.edge = (D.port (D.endAt r false)).edge at keyL
    change (D.islandSegment r).last.edge = (D.port (D.endAt r true)).edge at keyR
    cases i <;> cases j <;> simp [centerFee,centerArmFee,slotCost,contactFee,coreCost,Arm.key,keyL,keyR]

private theorem reverseCoreCost {U : Finset (Fin G.nV)} {u v : ↥U} (w : CoreWalk G U u v)
    (fee : Fin G.nE → ℕ) : w.reverse.original.price fee = w.original.price fee := by
  simp [CoreWalk.price_original]

theorem fragmentCost_uncolored (fee : Fin G.nE → ℕ) (s : D.CState classify) :
    ((D.extendedSegment s).toOutside.price fee : ℝ) =
      D.fragmentCost classify (fun k => (fee k.1 : ℝ)) (D.coreCost fee) s := by
  cases s with
  | inl i =>
    have orient (r : D.Record) (b : Bool) :
        ((D.islandSegment r).orient b).core.original.price fee = (D.islandSegment r).core.original.price fee := by
      cases b
      · rfl
      · exact reverseCoreCost _ _
    have he : (D.bankSegment i).core.original.price fee = (D.islandSegment i.val.1).core.original.price fee := orient _ _
    simp only [extendedSegment,Segment.toOutside,Walk.price_append,Walk.price,Nat.add_zero,Nat.cast_add,he,
      fragmentCost,coreCost,Arm.key]
  | inr p => simp [extendedSegment,Arm.terminalBank,Segment.toOutside,Walk.price,CoreWalk.original,fragmentCost,Arm.key]

theorem slotBill_uncolored (fee : Fin G.nE → ℕ) :
    D.slotsBill M classify fee (fun _ => 1) =
      (∑ z, D.centerWeight M classify z *
        D.slotCost classify (fun k => (fee k.1 : ℝ)) (D.coreCost fee) z) +
      ∑ i : D.CState classify, D.extendedMass i *
        D.fragmentCost classify (fun k => (fee k.1 : ℝ)) (D.coreCost fee) i := by
  simp only [slotsBill,mul_one,one_mul,D.slotCost_uncolored,D.fragmentCost_uncolored]

def redRoot (t : Terminal n m) : ℝ := if !terminalBlue t then 1 else 0

private theorem red_arm {U : Finset (Fin G.nV)} (a : Arm G U) (s : Terminal n m) (e : Fin G.nE)
    (ord : IsOrdinaryEdge G e) (color : a.blue = terminalBlue s) :
    ((if a.edge = e then 1 else 0 : ℕ) : ℝ) * redRoot s = if a.key = (e,true) then 1 else 0 := by
  by_cases eq : a.edge = e
  · have blue := a.blue_on_sleeve (eq ▸ ord)
    cases h : a.bit <;> simp [Arm.key,h,eq,redRoot,← color,blue]
  · simp [eq,Arm.key,redRoot]

theorem fragmentCost_red (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (priced : 0 < cutLength c e)
    (s : D.CState classify) :
    redRoot (D.extendedRoot s) * ((D.extendedSegment s).toOutside.price (fun f => if f = e then 1 else 0) : ℝ) =
      D.fragmentCost classify (fun k => if k = (e,true) then 1 else 0) (fun _ => 0) s := by
  rw [Segment.positive_edge_bill _ priced,mul_comm]
  cases s with
  | inl i =>
    obtain ⟨_,bc,rc,_,_⟩ := D.valid_of_tag classify i.property
    exact (red_arm (D.bankSegment i).last (D.bankRoot i) e ord (bc.trans rc.symm)).trans (zero_add _).symm
  | inr p =>
    have zero : (D.liftedPort p.val.1).edge ≠ e := by
      intro he
      have out : (D.liftedPort p.val.1).outside = G.terminal p.val.2 :=
        (D.port_map p.val.1 (fun _ u => u.outside)).trans p.property.2.2
      have adj := (D.liftedPort p.val.1).joins
      rw [he,out] at adj
      rcases adj with h|h
      · exact ord.2 _ (congrArg Prod.snd h)
      · exact ord.1 _ (congrArg Prod.fst h)
    simp [extendedSegment,Arm.terminalBank,fragmentCost,Arm.key,zero]

private theorem arm_contact_red (r : D.Record) (side : Bool) (i : D.CState classify)
    (s : Terminal n m) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (color : ((D.islandSegment r).arm side).blue = terminalBlue s ∨ ((D.islandSegment r).arm side).edge ≠ e) :
    (D.centerArmFee classify i ((D.islandSegment r).arm side).edge (fun f => if f = e then 1 else 0) : ℝ) *
      redRoot s = D.contactFee classify (fun k => if k = (e,true) then 1 else 0) (D.endAt r side) i := by
  cases i with
  | inr q => simp [centerArmFee,contactFee]
  | inl bank =>
    simp only [centerArmFee,contactFee,← D.arm_key_at]
    rcases color with col | ne
    · exact red_arm _ s e ord col
    · simp [ne,Arm.key]

private theorem edge_ne_of_terminal {U : Finset (Fin G.nV)} (arm : Arm G U) {t : Terminal n m}
    (term : arm.outside = G.terminal t) {e : Fin G.nE} (ord : IsOrdinaryEdge G e) : arm.edge ≠ e := by
  intro h
  have adj := arm.joins
  rw [h,term] at adj
  rcases adj with he|he
  · exact ord.2 _ (congrArg Prod.snd he)
  · exact ord.1 _ (congrArg Prod.fst he)

variable (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
  (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)

include crossings dual original in
theorem slotCost_red (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (priced : 0 < cutLength c e)
    (z : D.CenterSlot classify) (pos : 0 < D.centerWeight M classify z) :
    (D.centerFee classify (fun f => if f = e then 1 else 0) z : ℝ) *
      redRoot (D.extendedRoot (D.centerLeft classify z)) =
      D.slotCost classify (fun k => if k = (e,true) then 1 else 0) (fun _ => 0) z := by
  rcases z with ⟨i,j⟩ | ⟨i,q⟩ | ⟨r,i,j⟩
  · obtain ⟨cl,_,rc,_,_⟩ := D.valid_of_tag classify i.property
    exact red_arm (D.bankSegment i).first (D.bankRoot i) e ord (cl.trans rc.symm)
  · simp [centerFee,slotCost]
  · obtain ⟨core,left,_⟩ := D.core_slot_positive M classify pos
    let P := D.islandSegment r
    let rt := D.extendedRoot i
    have colors : (P.first.blue = terminalBlue rt ∨ P.first.edge ≠ e) ∧
        (P.last.blue = terminalBlue rt ∨ P.last.edge ≠ e) := by
      cases tag : D.chosenKind classify r with
      | none => simp [tag,coreRecord] at core
      | some k =>
        cases k with
        | bank f b s => simp [tag,coreRecord] at core
        | neutral b s t =>
          let K := D.extendedNeutralEnd M classify crossings dual original r tag false i left
          have root : rt = s := K.root
          obtain ⟨cl,cr,cs,_,_,_,_⟩ := D.valid_of_tag classify tag
          rw [root]
          exact ⟨Or.inl (cl.trans cs.symm),Or.inl (cr.trans cs.symm)⟩
        | cross a b =>
          obtain ⟨_,_,l,h⟩ := D.valid_of_tag classify tag
          exact ⟨Or.inr (edge_ne_of_terminal _ l ord),Or.inr (edge_ne_of_terminal _ h ord)⟩
    have l := D.arm_contact_red classify r false i rt e ord colors.1
    have h := D.arm_contact_red classify r true j rt e ord colors.2
    simp only [centerFee,slotCost,centerLeft,Nat.cast_add,CoreWalk.positive_edge_free (D.islandSegment r).core priced,Nat.cast_zero,add_zero,add_mul]
    exact congrArg₂ (· + ·) l h

include crossings dual original in
theorem slotBill_red (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (priced : 0 < cutLength c e) :
    D.slotsBill M classify (fun f => if f = e then 1 else 0) redRoot =
      (∑ z, D.centerWeight M classify z *
        D.slotCost classify (fun k => if k = (e,true) then 1 else 0) (fun _ => 0) z) +
      ∑ i : D.CState classify, D.extendedMass i *
        D.fragmentCost classify (fun k => if k = (e,true) then 1 else 0) (fun _ => 0) i := by
  unfold slotsBill
  apply congrArg₂ (· + ·)
  · apply Fintype.sum_congr
    intro z
    rcases (D.centerWeight_nonneg M classify z).eq_or_lt with dead|pos
    · simp [← dead]
    · rw [D.slotCost_red M classify crossings dual original e ord priced z pos]
  · simp only [D.fragmentCost_red classify e ord priced]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
