import Multiflow.Algorithm.TightEdgePaths.DoubleCliquePhysicalEventBalance
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryClass

/-! The incoming and outgoing event of a root-facing local stock entry are
determined by the orientation of its selected segment class. This gives
the column and row equations for every bank incident to an ordinary sleeve. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)

abbrev Record := (U : Component G c) × Fin (D.stock U).length

def recordOf (a : D.End) : D.Record := ⟨a.1,a.2.1⟩
def endAt (r : D.Record) (b : Bool) : D.End := ⟨r.1,r.2,b⟩

noncomputable def recordMass (r : D.Record) : ℝ := ((D.stock r.1).get r.2).2 / 2

def baseVertex (U : Component G c) : Fin G.nV := U.minVertex

theorem baseVertex_ordinary (U : Component G c) : Ordinary G (baseVertex U) := U.minVertex_spec.1

theorem baseVertex_eq (U : Component G c) :
    U.val = zeroComponent G c (baseVertex U) := U.minVertex_spec.2.symm

noncomputable def nativeSegment (r : D.Record) : Segment G r.1.val :=
  segmentOf ((D.stock r.1).get r.2).1

noncomputable def islandSegment (r : D.Record) : Segment G (zeroComponent G c (baseVertex r.1)) :=
  baseVertex_eq r.1 ▸ D.nativeSegment r

noncomputable def chosenKind
    (h : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
    (r : D.Record) : Option (SegmentKind n m) :=
  if hp : 0 < D.recordMass r then some (h r hp).kind else none

theorem chosenKind_valid
    (h : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
    (r : D.Record) (hp : 0 < D.recordMass r) :
    ∃ k, D.chosenKind h r = some k ∧ k.Valid (D.islandSegment r) := by
  exact ⟨(h r hp).kind,dif_pos hp,(h r hp).kind_valid⟩

/-- `outgoing=false` selects the entry. The physical side of that stock
record equals the flip bit. The other physical side is its exit. -/
def selectedSide (outgoing : Bool) : Option (SegmentKind n m) → Option Bool
  | some (.bank flip _ _) => some (if outgoing then !flip else flip)
  | _ => none

variable {sleeve : Fin G.nE → Bool}
  (kind : D.Record → Option (SegmentKind n m))

noncomputable def bankOwner (outgoing : Bool) (a : D.MarkedEnd sleeve) : Option D.Record :=
  if selectedSide outgoing (kind (D.recordOf a.val)) = some a.val.2.2 then some (D.recordOf a.val) else none

theorem owner_at (outgoing : Bool) (a : D.MarkedEnd sleeve) (r : D.Record) (b : Bool)
    (tag : selectedSide outgoing (kind r) = some b) :
    D.bankOwner kind outgoing a = some r ↔ a.val = D.endAt r b := by
  constructor
  · intro ha
    unfold bankOwner at ha
    split_ifs at ha with selected
    · have eq := Option.some.inj ha
      rw [eq,tag] at selected
      have side := Option.some.inj selected
      calc
        a.val = D.endAt (D.recordOf a.val) a.val.2.2 := rfl
        _ = D.endAt r b := by rw [eq,side]
  · intro ha
    have rec : D.recordOf a.val = r := congrArg D.recordOf ha
    have side : a.val.2.2 = b := congrArg (fun a : D.End => a.2.2) ha
    simp [bankOwner,rec,tag,side]

variable {x : Fin G.nE → ℝ} {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)

/-- For the actual selected entry of every bank, the center contribution
and all predecessor shares sum to exactly the input stock weight divided
by two. No numerical marginal hypothesis is required. -/
theorem physical_column (r : D.Record) {flip blue : Bool} {s : Terminal n m}
    (bank : kind r = some (.bank flip blue s))
    (marked : sleeve (D.port (D.endAt r flip)).edge = true) :
    M.centerInput (D.bankOwner kind true) (D.bankOwner kind false) r +
      (∑ i, M.between (D.bankOwner kind true) (D.bankOwner kind false) i r) = D.recordMass r := by
  let b : D.MarkedEnd sleeve := ⟨D.endAt r flip,marked⟩
  apply M.bank_column_at (D.bankOwner kind true) (D.bankOwner kind false) r b
  intro a
  rw [D.owner_at kind false a r flip (by simp [bank,selectedSide])]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- The same equality in the reverse direction supplies the row split of
each bank whose selected root-facing arm is an ordinary sleeve. -/
theorem physical_row (r : D.Record) {flip blue : Bool} {s : Terminal n m}
    (bank : kind r = some (.bank flip blue s))
    (marked : sleeve (D.port (D.endAt r (!flip))).edge = true) :
    M.centerInput (D.bankOwner kind false) (D.bankOwner kind true) r +
      (∑ j, M.between (D.bankOwner kind true) (D.bankOwner kind false) r j) = D.recordMass r := by
  let b : D.MarkedEnd sleeve := ⟨D.endAt r (!flip),marked⟩
  rw [M.bank_rows]
  change SleeveMatching.received (D.bankOwner kind true) r = D.mass b.val
  classical
  have test (a : D.MarkedEnd sleeve) : D.bankOwner kind true a = some r ↔ a = b := by
    rw [D.owner_at kind true a r (!flip) (by simp [bank,selectedSide])]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [SleeveMatching.received,test]

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
