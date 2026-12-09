import Multiflow.Model.Networks.DoubleCliqueTerminalBankSystem
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalNeutral

/-! All possible middle records of the physical assembly, with weights
computed on the same original stock-end transportation matrix. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

abbrev CBank := D.BankState (D.chosenKind classify)
abbrev CPrivate := D.PrivateArmState (D.chosenKind classify)
abbrev CState := D.TerminalBankState (D.chosenKind classify)

def entryEnd (i : D.CBank classify) : D.End := D.endAt i.val.1 i.val.2.1

theorem entryEnd_inj : Function.Injective (D.entryEnd classify) := by
  intro i j h
  exact D.bankState_record_injective (congrArg D.recordOf h)

theorem privateEnd_inj : Function.Injective (fun p : D.CPrivate classify => p.val.1) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext h
  exact G.terminal_injective (p.property.2.2.symm.trans ((congrArg (fun a => (D.port a).outside) h).trans q.property.2.2))

def coreRecord : Option (SegmentKind n m) → Bool
  | some (.neutral _ _ _) | some (.cross _ _) => true
  | _ => false

noncomputable def endTraffic (a b : D.End) : ℝ :=
  if ha : sleeve (D.port a).edge = true then
    if hb : sleeve (D.port b).edge = true then M.traffic ⟨a,ha⟩ ⟨b,hb⟩ else 0
  else 0

theorem endTraffic_nonneg (a b : D.End) : 0 ≤ D.endTraffic M a b := by
  unfold endTraffic
  split <;> try exact le_rfl
  split <;> first | exact M.traffic_nonnegative _ _ | exact le_rfl

theorem endTraffic_symmetric (a b : D.End) : D.endTraffic M a b = D.endTraffic M b a := by
  unfold endTraffic
  split_ifs <;> first | exact M.traffic_symmetric _ _ | rfl

theorem endTraffic_positive {a b : D.End} (h : 0 < D.endTraffic M a b) :
    ∃ ha hb, 0 < M.traffic ⟨a,ha⟩ ⟨b,hb⟩ := by
  unfold endTraffic at h
  split at h
  · split at h
    · exact ⟨_,_,h⟩
    · exact (lt_irrefl _ h).elim
  · exact (lt_irrefl _ h).elim

theorem endTraffic_opposite {a b : D.End} (h : 0 < D.endTraffic M a b) : D.sideOf a ≠ D.sideOf b := by
  obtain ⟨ha,hb,p⟩ := D.endTraffic_positive M h
  obtain ⟨eq,opp,_⟩ := M.traffic_physical _ _ p
  intro same
  have edge : (D.port a).edge = (D.port b).edge := congrArg Prod.fst eq
  have gates : (D.port a).gate.val = (D.port b).gate.val := by
    rw [D.sideOf_gate a,D.sideOf_gate b,same,edge]
  exact (D.port a).exterior (opp.trans gates.symm ▸ (D.port a).gate.property)

include good in
theorem private_unmarked (p : D.CPrivate classify) : sleeve (D.port p.val.1).edge = false := by
  cases he : sleeve (D.port p.val.1).edge with
  | false => rfl
  | true =>
    obtain ⟨hl,hr⟩ := (good _ he).1
    rcases (D.port p.val.1).joins with e|e
    · rw [e] at hr
      exact (hr _ p.property.2.2).elim
    · rw [e] at hl
      exact (hl _ p.property.2.2).elim

noncomputable def contact (a : D.End) : D.CState classify → ℝ
  | .inl i => D.endTraffic M a (D.entryEnd classify i)
  | .inr p => if p.val.1 = a then D.mass a else 0

abbrev CenterSlot := (D.CBank classify × D.CBank classify) ⊕
  (D.CBank classify × D.CPrivate classify) ⊕ (D.Record × D.CState classify × D.CState classify)

noncomputable instance centerSlotFintype : Fintype (D.CenterSlot classify) := by
  classical
  letI : Fintype (D.CBank classify) := inferInstance
  letI : Fintype (D.CPrivate classify) := inferInstance
  letI : Fintype (D.CState classify) := inferInstance
  letI : Fintype D.Record := inferInstance
  unfold CenterSlot
  infer_instance

def centerLeft : D.CenterSlot classify → D.CState classify
  | .inl (i,_) => .inl i
  | .inr (.inl (i,_)) => .inl i
  | .inr (.inr (_,l,_)) => l

def centerRight : D.CenterSlot classify → D.CState classify
  | .inl (_,j) => .inl j
  | .inr (.inl (_,p)) => .inr p
  | .inr (.inr (_,_,r)) => r

noncomputable def localCenterWeight (r : D.Record) (i j : D.CState classify) : ℝ :=
  if coreRecord (D.chosenKind classify r) then
    D.contact M classify (D.endAt r false) i * D.contact M classify (D.endAt r true) j / D.recordMass r else 0

noncomputable def seamWeight (i j : D.CBank classify) : ℝ :=
  if D.sideOf (D.entryEnd classify i) then 0 else D.endTraffic M (D.entryEnd classify i) (D.entryEnd classify j)

noncomputable def terminalWeight (i : D.CBank classify) (p : D.CPrivate classify) : ℝ :=
  if p.val.1 = D.entryEnd classify i then D.recordMass i.val.1 else 0

noncomputable def centerWeight : D.CenterSlot classify → ℝ
  | .inl (i,j) => D.seamWeight M classify i j
  | .inr (.inl (i,p)) => D.terminalWeight classify i p
  | .inr (.inr (r,i,j)) => D.localCenterWeight M classify r i j

theorem contact_nonneg (a : D.End) (s : D.CState classify) : 0 ≤ D.contact M classify a s := by
  cases s with
  | inl i => exact D.endTraffic_nonneg M _ _
  | inr p =>
    change 0 ≤ if p.val.1 = a then _ else 0
    split_ifs with h
    · exact h ▸ p.property.1.le
    · exact le_rfl

theorem core_mass {r : D.Record} (h : coreRecord (D.chosenKind classify r) = true) : 0 < D.recordMass r := by
  by_contra hz
  simp [chosenKind,hz,coreRecord] at h

theorem centerWeight_nonneg (z : D.CenterSlot classify) : 0 ≤ D.centerWeight M classify z := by
  rcases z with ⟨i,j⟩ | ⟨i,p⟩ | ⟨r,i,j⟩
  · simp only [centerWeight,seamWeight]
    split <;> first | exact le_rfl | exact D.endTraffic_nonneg M _ _
  · simp only [centerWeight,terminalWeight]
    split <;> first | exact (D.bankMass_positive classify i).le | exact le_rfl
  · simp only [centerWeight,localCenterWeight]
    split <;> first | exact div_nonneg (mul_nonneg (D.contact_nonneg M classify _ _) (D.contact_nonneg M classify _ _)) (D.core_mass classify (by assumption)).le | exact le_rfl

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
