import Multiflow.Model.Networks.DoubleCliqueTerminalBankSystem
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalNeutral
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedCenter

/-! Realization of positive centers using both the oriented stock banks
and private terminal arms of the original graph. Every middle comes with
its exact cost for arbitrary fees on the original physical edge numbers. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry Sewing
open private entry_data from Multiflow.Existence.Reassembly.DoubleCliquePhysicalSeam
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

private abbrev Banks := D.BankState (D.chosenKind classify)
private abbrev Ext := D.TerminalBankState (D.chosenKind classify)
private abbrev Priv := D.PrivateArmState (D.chosenKind classify)

abbrev CenterEndContact (a : D.End) : Ext D classify → Prop
  | .inl i => ∃ u v : D.MarkedEnd sleeve, u.val = a ∧
      v.val = D.endAt i.val.1 i.val.2.1 ∧ 0 < M.traffic u v
  | .inr p => p.val.1 = a

structure RealizedMiddle (i j : Ext D classify) (bill : (Fin G.nE → ℕ) → ℕ) where
  distinct : D.extendedRoot i ≠ D.extendedRoot j
  middle : CenterRecord D.extendedBase D.extendedSegment D.extendedHeight i j
    (cutScale G c * dist (D.extendedRoot i) (D.extendedRoot j))
  cost : ∀ fee, (middle.walk D.extendedBase D.extendedSegment D.extendedHeight).price fee = bill fee

theorem valid_of_tag {r : D.Record} {k} (tag : D.chosenKind classify r = some k) :
    k.Valid (D.islandSegment r) := by
  unfold chosenKind at tag
  split at tag
  · rename_i h
    exact Option.some.inj tag ▸ (classify r h).kind_valid
  · contradiction

private theorem bankOwns (i : Banks D classify) (u : D.MarkedEnd sleeve)
    (entry : u.val = D.endAt i.val.1 i.val.2.1) :
    D.bankOwner (D.chosenKind classify) false u = some i.val.1 :=
  (D.owner_at _ false u _ _ (by simp [i.property,selectedSide])).mpr entry

noncomputable def extendedSeam (crossings : D.HasCrossings sleeve) (i j : Banks D classify)
    (a b : D.MarkedEnd sleeve) (ea : a.val = D.endAt i.val.1 i.val.2.1)
    (eb : b.val = D.endAt j.val.1 j.val.2.1) (flow : 0 < M.traffic a b) :
    D.RealizedMiddle classify (.inl i) (.inl j) (fun fee => fee (D.bankSegment i).first.edge) := by
  obtain ⟨apart,_,ds,eq,len⟩ := D.matched_entry_geometry M classify crossings i j a b flow
    (D.bankOwns classify i a ea) (D.bankOwns classify j b eb)
  exact ⟨apart,.seam ds eq len,fun fee => Arm.across_price _ _ ds eq fee⟩

/-- Read non-dependent fields of the private arm using the actual endpoint row. -/
theorem private_port_at {p : Priv D classify} {r : D.Record} {side : Bool}
    (h : p.val.1 = D.endAt r side) {Y : Type*} (f : ∀ U, Arm G U → Y) :
    f _ (D.liftedPort p.val.1) = f _ ((D.islandSegment r).arm side) := by
  rw [h]
  rfl

theorem private_terminal_at {p : Priv D classify} {r : D.Record} {side : Bool}
    (h : p.val.1 = D.endAt r side) : ((D.islandSegment r).arm side).outside = G.terminal p.val.2 :=
  (D.private_port_at classify h (fun _ u => u.outside)).symm.trans
    ((D.port_map p.val.1 (fun _ u => u.outside)).trans p.property.2.2)

noncomputable def extendedTerminalEntry (dual : PinnedDuality G)
    (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
    (i : Banks D classify) (p : Priv D classify) (entry : p.val.1 = D.endAt i.val.1 i.val.2.1) :
    D.RealizedMiddle classify (.inl i) (.inr p) (fun _ => 0) := by
  let arm := (D.bankSegment i).first
  have port {Y : Type} (f : ∀ U, Arm G U → Y) : f _ (D.liftedPort p.val.1) = f _ arm := by
    rw [entry,D.lifted_bank_entry classify i]
    rfl
  have terminal : arm.outside = G.terminal p.val.2 :=
    (port (Y := Fin G.nV) (fun _ u => u.outside)).symm.trans ((D.port_map p.val.1 (fun _ u => u.outside)).trans p.property.2.2)
  obtain ⟨col,role⟩ := entry_data D classify i
  have ends := arm.terminal_cases dual (original arm) terminal
  change arm.role c arm.blue = some (.away (D.bankRoot i)) at role
  rw [role] at ends
  obtain ⟨apart,len⟩ := ends.away_eq
  have sameColor : arm.blue = terminalBlue p.val.2 := by
    unfold Arm.blue
    rw [terminal,actualColor_terminal]
  have red := col.trans sameColor
  have dt : dist (D.bankRoot i) p.val.2 = 2 := by
    generalize D.bankRoot i = s at red apart ⊢
    generalize p.val.2 = t at red apart ⊢
    cases s <;> cases t <;> simp_all [terminalBlue,dist]
  have gate : arm.gate.val = (D.extendedSegment (.inr p)).first.gate.val :=
    (port (fun _ a => a.gate.val)).symm
  let P := arm.terminalBank
  have height : D.extendedHeight (.inr p) = cutLength c arm.edge := by
    have h := (D.liftedPort p.val.1).joins
    rw [(D.port_map p.val.1 (fun _ u => u.outside)).trans p.property.2.2] at h
    have l := (arm_price c p.val.2 h).trans (height_on_island c (D.liftedPort p.val.1).gate.property _)
    exact l.symm.trans (congrArg (cutLength c) (port (fun _ u => u.edge)))
  refine ⟨apart,.internal (D.bankBase i) P rfl gate ?_,?_⟩
  · change D.bankHeight i + D.extendedHeight (.inr p) = cutScale G c * dist (D.bankRoot i) p.val.2
    rw [height,dt,Nat.mul_comm]
    exact len
  · intro fee
    simp [CenterRecord.walk,P,Arm.terminalBank,CoreWalk.original,Walk.price]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

