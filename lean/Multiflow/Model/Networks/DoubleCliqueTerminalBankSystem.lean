import Multiflow.Existence.Reassembly.DoubleCliquePhysicalBankSystem

/-! Add the single-edge private terminal arms at the ends of central
records and at the entry of a bank. They start at the actual local gate,
have full local mass, and are never reached by a bank transition. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)

def privateSide (side : Bool) : Option (SegmentKind n m) → Bool
  | some (.bank flip _ _) => side == flip
  | some (.neutral _ _ _) | some (.cross _ _) => true
  | none => false

variable (kind : D.Record → Option (SegmentKind n m))

abbrev PrivateArmState := {a : D.End × Terminal n m //
  0 < D.mass a.1 ∧ privateSide a.1.2.2 (kind (D.recordOf a.1)) = true ∧
    (D.port a.1).outside = G.terminal a.2}

abbrev TerminalBankState := D.BankState kind ⊕ D.PrivateArmState kind

variable {kind}

noncomputable def extendedBase : D.TerminalBankState kind → Fin G.nV
  | .inl i => D.bankBase i
  | .inr a => baseVertex a.val.1.1

noncomputable def extendedSegment : (s : D.TerminalBankState kind) → Segment G (zeroComponent G c (D.extendedBase s))
  | .inl i => D.bankSegment i
  | .inr a => (D.liftedPort a.val.1).terminalBank

def extendedRoot : D.TerminalBankState kind → Terminal n m
  | .inl i => D.bankRoot i
  | .inr a => a.val.2

noncomputable def extendedHeight := rootDistance (c := c) (D.extendedBase (kind := kind)) D.extendedRoot

noncomputable def extendedMass : D.TerminalBankState kind → ℝ
  | .inl i => D.recordMass i.val.1
  | .inr a => D.mass a.val.1

private noncomputable def includeLink (i : D.BankState kind) (l : PortMatch D.bankBase D.bankSegment D.bankRoot D.bankHeight i) :
    PortMatch D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight (.inl i : D.TerminalBankState kind) := by
  cases l with
  | terminal atRoot height => exact .terminal atRoot height
  | sleeve j disjoint same root height => exact .sleeve (.inl j) disjoint same root height

private noncomputable def privateLink (a : D.PrivateArmState kind) :
    PortMatch D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight (.inr a : D.TerminalBankState kind) :=
  terminalArmMatch D.extendedBase D.extendedSegment D.extendedRoot
    ((D.port_map a.val.1 (fun _ p => p.outside)).trans a.property.2.2)

variable {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

private abbrev State := D.TerminalBankState (D.chosenKind classify)

abbrev ExtendedChoice : State D classify → Type
  | .inl i => D.BankChoice M classify i
  | .inr _ => Unit

noncomputable instance extendedChoiceFintype (s : State D classify) : Fintype (D.ExtendedChoice M classify s) := by
  cases s with
  | inl i => exact D.bankChoiceFintype M classify i
  | inr a => exact inferInstanceAs (Fintype Unit)

noncomputable def extendedShare : (s : State D classify) → D.ExtendedChoice M classify s → ℝ
  | .inl i,a => D.branchShare M classify i a
  | .inr t,_ => D.mass t.val.1

theorem extendedMass_positive (s : State D classify) : 0 < D.extendedMass s := by
  cases s with
  | inl i => exact D.bankMass_positive classify i
  | inr a => exact a.property.1

theorem extendedShare_positive (s : State D classify) (a : D.ExtendedChoice M classify s) :
    0 < D.extendedShare M classify s a := by
  cases s with
  | inl i => exact D.branchShare_positive M classify i a
  | inr t => exact t.property.1

variable (crossings : D.HasCrossings sleeve) (terminal : D.TerminalLinks (sleeve := sleeve) classify)

include crossings in
theorem extendedShare_sum (s : State D classify) : ∑ a, D.extendedShare M classify s a = D.extendedMass s := by
  cases s with
  | inl i => exact D.branchShare_sum M classify crossings i
  | inr t => exact Fintype.sum_unique _

noncomputable def extendedLink : (s : State D classify) → D.ExtendedChoice M classify s →
    PortMatch D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight s
  | .inl i,a => D.includeLink i (D.branchLink M classify crossings terminal i a).val
  | .inr t,_ => D.privateLink t

noncomputable def terminalBankSystem : RealSewing.System G (State D classify) (D.ExtendedChoice M classify) :=
  realSystemOfMatches D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight
    (D.extendedLink M classify crossings terminal) D.extendedMass (D.extendedMass_positive classify)
    (D.extendedShare M classify) (fun i a => (D.extendedShare_positive M classify i a).le)
    (D.extendedShare_sum M classify crossings)

theorem extended_next_bank (i : D.BankState (D.chosenKind classify)) (a : D.BankChoice M classify i) :
    RealSewing.next (D.terminalBankSystem M classify crossings terminal) (.inl i) a =
      (RealSewing.next (D.physicalBankSystem M classify crossings terminal) i a).map Sum.inl := by
  simp only [RealSewing.next,terminalBankSystem,physicalBankSystem,realSystemOfMatches,extendedLink]
  generalize (D.branchLink M classify crossings terminal i a).val = l
  cases l <;> rfl

theorem extended_next_private (t : D.PrivateArmState (D.chosenKind classify)) (a : Unit) :
    RealSewing.next (D.terminalBankSystem M classify crossings terminal) (.inr t) a = none := rfl

theorem extended_private_probability (t : D.PrivateArmState (D.chosenKind classify)) (a : Unit) :
    (D.terminalBankSystem M classify crossings terminal).prob (.inr t) a = 1 := by
  exact div_self t.property.1.ne'

theorem extended_incoming_bank (i : D.BankState (D.chosenKind classify)) :
    RealSewing.incoming (D.terminalBankSystem M classify crossings terminal) D.extendedMass (.inl i) =
      RealSewing.incoming (D.physicalBankSystem M classify crossings terminal) (fun j => D.recordMass j.val.1) i := by
  classical
  unfold RealSewing.incoming
  rw [Fintype.sum_sum_type]
  simp only [D.extended_next_private M classify crossings terminal,reduceCtorEq,if_false,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [D.extended_next_bank M classify crossings terminal]
  cases RealSewing.next (D.physicalBankSystem M classify crossings terminal) j a with
  | none => rfl
  | some q =>
    change (if some (Sum.inl q : State D classify) = some (Sum.inl i) then _ else _) = _
    simp only [Option.some.injEq,Sum.inl.injEq]
    rfl

theorem extended_incoming_private (t : D.PrivateArmState (D.chosenKind classify)) :
    RealSewing.incoming (D.terminalBankSystem M classify crossings terminal) D.extendedMass (.inr t) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro a _
  cases s with
  | inl i =>
    rw [D.extended_next_bank M classify crossings terminal]
    cases RealSewing.next (D.physicalBankSystem M classify crossings terminal) i a <;> simp
  | inr q => rw [D.extended_next_private M classify crossings terminal]; rfl

noncomputable def extendedSource : State D classify → ℝ
  | .inl i => D.bankSource M classify i
  | .inr a => D.mass a.val.1

/-- Every physical bank keeps its original source and incoming column.
A private arm has no predecessor and its source is its full occurrence mass. -/
theorem terminalBankSystem_balance (s : State D classify) :
    D.extendedSource M classify s +
      RealSewing.incoming (D.terminalBankSystem M classify crossings terminal) D.extendedMass s =
      D.extendedMass s := by
  cases s with
  | inl i =>
    rw [D.extended_incoming_bank]
    exact D.system_balance M classify crossings terminal i
  | inr a =>
    rw [D.extended_incoming_private,add_zero]
    rfl

/-- Choose a single physical arm at an eligible side of a positive record.
For a neutral or a cross record the tag allows either side. -/
noncomputable def privateAt (r : D.Record) (side : Bool) (t : Terminal n m)
    (pos : 0 < D.recordMass r) (eligible : privateSide side (D.chosenKind classify r) = true)
    (endpt : ((D.islandSegment r).arm side).outside = G.terminal t) :
    D.PrivateArmState (D.chosenKind classify) :=
  ⟨⟨D.endAt r side,t⟩,pos,eligible,(D.port_map _ (fun _ p => p.outside)).symm.trans endpt⟩

@[simp] theorem privateAt_segment (r : D.Record) (side : Bool) (t : Terminal n m)
    (pos : 0 < D.recordMass r) (eligible : privateSide side (D.chosenKind classify r) = true)
    (endpt : ((D.islandSegment r).arm side).outside = G.terminal t) :
    D.extendedSegment (.inr (D.privateAt classify r side t pos eligible endpt)) =
      ((D.islandSegment r).arm side).terminalBank := rfl

@[simp] theorem privateAt_mass (r : D.Record) (side : Bool) (t : Terminal n m)
    (pos : 0 < D.recordMass r) (eligible : privateSide side (D.chosenKind classify r) = true)
    (endpt : ((D.islandSegment r).arm side).outside = G.terminal t) :
    D.extendedMass (.inr (D.privateAt classify r side t pos eligible endpt)) = D.recordMass r := rfl


theorem lifted_bank_entry (i : D.BankState (D.chosenKind classify)) :
    D.liftedPort (D.endAt i.val.1 i.val.2.1) = (D.bankSegment i).first := by
  change (D.islandSegment i.val.1).arm i.val.2.1 = ((D.islandSegment i.val.1).orient i.val.2.1).first
  cases i.val.2.1 <;> rfl

/-- An entry meeting its private terminal has one counterpart at exactly
the same gate. Its core walk is empty. -/
noncomputable def privateEntry (i : D.BankState (D.chosenKind classify)) {t : Terminal n m}
    (endpt : (D.bankSegment i).first.outside = G.terminal t) : D.PrivateArmState (D.chosenKind classify) :=
  ⟨⟨D.endAt i.val.1 i.val.2.1,t⟩,D.bankMass_positive classify i,
    by change privateSide i.val.2.1 (D.chosenKind classify i.val.1) = true; simp [i.property,privateSide],
    (D.port_map _ (fun _ p => p.outside)).symm.trans ((congrArg Arm.outside (D.lifted_bank_entry classify i)).trans endpt)⟩

theorem privateEntry_segment (i : D.BankState (D.chosenKind classify)) {t : Terminal n m}
    (endpt : (D.bankSegment i).first.outside = G.terminal t) :
    D.extendedSegment (.inr (D.privateEntry classify i endpt)) = (D.bankSegment i).first.terminalBank := by
  exact congrArg Arm.terminalBank (D.lifted_bank_entry classify i)

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
