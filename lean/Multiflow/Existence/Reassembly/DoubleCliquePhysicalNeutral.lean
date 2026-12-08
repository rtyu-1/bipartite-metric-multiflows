import Multiflow.Existence.Reassembly.DoubleCliquePhysicalSeam

/-! Recover the bank contacts at an actual matched neutral stock record. -/
open private Multiflow.DoubleClique.CutParity.Recovery.LocalStocks.away_kind
  from Multiflow.Center.Matchings.DoubleCliquePhysicalEventRoles
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

private theorem neutral_valid {r : D.Record} {blue : Bool} {s t : Terminal n m}
    (kind : D.chosenKind classify r = some (.neutral blue s t)) :
    (SegmentKind.neutral blue s t).Valid (D.islandSegment r) := by
  unfold chosenKind at kind
  split at kind
  · rename_i positive
    have valid := (classify r positive).kind_valid
    rwa [Option.some.inj kind] at valid
  · contradiction

private theorem opposite_neutral {T : Type} {s : T} {L N : ℕ} {du dv : T → ℕ}
    {r : Option (PortRole T)} (h : SleeveEnds L N du dv (some (.neutral s)) r) :
    r = some (.away s) ∧ dv s + L = N := by
  cases h with | fromGate _ len => exact ⟨rfl,len⟩

/-- Data about the partner of one marked end of a neutral record. The
bank is the record at the partner occurrence, with its selected entry,
its original root and its exact price up to the neutral gate. -/
structure NeutralContact (r : D.Record) (side : Bool) (partner : D.MarkedEnd sleeve)
    (root : Terminal n m) where
  bank : D.BankState (D.chosenKind classify)
  record : bank.val.1 = D.recordOf partner.val
  entry : D.bankOwner (D.chosenKind classify) false partner = some bank.val.1
  root_eq : D.bankRoot bank = root
  disjoint : Disjoint (zeroComponent G c (D.bankBase bank)) (zeroComponent G c (baseVertex r.1))
  same : (D.bankSegment bank).first.key = ((D.islandSegment r).arm side).key
  half : D.bankHeight bank + cutLength c (D.bankSegment bank).first.edge = cutScale G c

noncomputable def matched_neutral_contact (crossings : D.HasCrossings sleeve)
    (r : D.Record) {blue : Bool} {s t : Terminal n m}
    (kind : D.chosenKind classify r = some (.neutral blue s t)) (side : Bool)
    (a b : D.MarkedEnd sleeve) (port : a.val = D.endAt r side) (flow : 0 < M.traffic a b) :
    D.NeutralContact classify r side b (if side then t else s) := by
  classical
  apply Classical.choice
  let root := if side then t else s
  obtain ⟨fc,lc,_,_,_,first,last⟩ := D.neutral_valid classify kind
  have roleAt : ((D.islandSegment r).arm side).role c ((D.islandSegment r).arm side).blue =
      some (.neutral root) := by
    cases side <;> simp_all only [Segment.arm,root,Bool.false_eq_true,if_false,if_true]
  have roleA : (D.port a.val).role c (D.port a.val).blue = some (.neutral root) := by
    rw [port,← D.port_map (D.endAt r side) (fun _ p => p.role c p.blue)]
    exact roleAt
  obtain ⟨src,dst,cross⟩ := crossings a
  have geo := cross.sleeveEnds
  unfold Arm.role at roleA
  rw [roleA] at geo
  obtain ⟨back,len⟩ := opposite_neutral geo
  obtain ⟨keys,out,inside⟩ := M.traffic_physical a b flow
  have color : (D.port a.val).blue = (D.port b.val).blue := by
    rw [(D.port a.val).blue_on_sleeve (good _ a.property).1,
      (D.port b.val).blue_on_sleeve (good _ b.property).1]
    exact congrArg (!·) (congrArg Prod.snd keys)
  have roleB : (D.port b.val).role c (D.port b.val).blue = some (.away root) := by
    unfold Arm.role
    rwa [← color,← out,inside]
  have bOrd : Ordinary G (D.liftedPort b.val).outside := by
    rw [D.port_map b.val (fun _ p => p.outside),inside]
    exact zeroComponent_ordinary G c ((baseVertex_eq a.val.1).le (D.port a.val).gate.property)
  have bRole := (D.port_map b.val (fun _ p => p.role c p.blue)).trans roleB
  obtain ⟨k,tag,valid⟩ := D.chosenKind_valid classify (D.recordOf b.val)
    (lt_of_lt_of_le flow (M.traffic_le_mass a b))
  obtain ⟨colorB,kEq,_⟩ := Multiflow.DoubleClique.CutParity.Recovery.LocalStocks.away_kind
    (D.islandSegment (D.recordOf b.val)) valid bOrd bRole
  rw [kEq] at tag
  let i : D.BankState (D.chosenKind classify) := ⟨(D.recordOf b.val,b.val.2.2,colorB,root),tag⟩
  have entry : D.bankOwner (D.chosenKind classify) false b = some i.val.1 := by
    simp [bankOwner,i,tag,selectedSide]
  have disj := (D.regions_disjoint M a b flow).symm
  have base : a.val.1 = r.1 := congrArg Sigma.fst port
  rw [base] at disj
  have aKey : ((D.islandSegment r).arm side).key = (D.port a.val).key := by
    rw [port,← D.port_map (D.endAt r side) (fun _ u => u.key)]
    rfl
  have bKey := D.bank_entry_map classify i b entry (fun _ u => u.key)
  have same := bKey.trans (keys.symm.trans aKey.symm)
  refine ⟨⟨i,rfl,entry,rfl,disj,same,?_⟩⟩
  change rootHeight c root (D.port a.val).outside + cutLength c (D.port a.val).edge = _ at len
  rw [out,height_on_island c ((baseVertex_eq b.val.1).le (D.port b.val).gate.property)] at len
  have edge : (D.bankSegment i).first.edge = (D.port a.val).edge :=
    congrArg Prod.fst (bKey.trans keys.symm)
  rw [edge]
  exact len

structure NeutralCenter (r : D.Record) (first last : D.MarkedEnd sleeve) (s t : Terminal n m) where
  left : D.NeutralContact classify r false first s
  right : D.NeutralContact classify r true last t
  distinct : D.bankRoot left.bank ≠ D.bankRoot right.bank
  center : CenterRecord D.bankBase D.bankSegment D.bankHeight left.bank right.bank
    (cutScale G c * dist (D.bankRoot left.bank) (D.bankRoot right.bank))

/-- Glue the two independently matched partners across the very segment
of the chosen neutral stock record. Its roots are distinct terminals of
one color, and each side contributes one full cut scale. -/
noncomputable def matched_neutral_center (crossings : D.HasCrossings sleeve)
    (r : D.Record) {blue : Bool} {s t : Terminal n m}
    (kind : D.chosenKind classify r = some (.neutral blue s t))
    (a b u v : D.MarkedEnd sleeve)
    (first : a.val = D.endAt r false) (last : b.val = D.endAt r true)
    (leftFlow : 0 < M.traffic a u) (rightFlow : 0 < M.traffic b v) :
    D.NeutralCenter classify r u v s t := by
  let l : D.NeutralContact classify r false u s :=
    D.matched_neutral_contact M classify crossings r kind false a u first leftFlow
  let d : D.NeutralContact classify r true v t :=
    D.matched_neutral_contact M classify crossings r kind true b v last rightFlow
  obtain ⟨_,_,cs,ct,st,_,_⟩ := D.neutral_valid classify kind
  have apart : D.bankRoot l.bank ≠ D.bankRoot d.bank := by rwa [l.root_eq,d.root_eq]
  have dt : dist s t = 2 := by cases s <;> cases t <;> simp_all [dist,terminalBlue]
  refine ⟨l,d,apart,.neutral (baseVertex r.1) (D.islandSegment r) l.disjoint d.disjoint l.same d.same ?_⟩
  rw [l.root_eq,d.root_eq,dt]
  have left := l.half
  have right := d.half
  omega

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
