import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkAttainment
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoadPhysical
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkSize

/-! The optimal stock returned at a frozen cut is the one obtained by
running the physical reader. Every enumeration of the local atoms works. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly EdgePriceQuery
open scoped Classical
namespace WalkTrace
variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c)
  (index : Fin a ≃ D.Record) (dual : PinnedDuality B.G) (atom : D.Atomic)
  (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
  (classes : ∀ r : D.Record, SegmentClass B.c (D.islandSegment r))

/-- Test each parent edge against the frozen sweep once. Both gate
selection and matching look up this same table. -/
def mask (B : Instance n m) : Vector Bool B.G.nE :=
  Vector.ofFn fun e => decide (e ∈ B.cut)

private theorem mask_eq (e : Fin B.G.nE) : (mask B)[e.val] = pricedSleeve B.c e := by
  simp only [mask,Vector.getElem_ofFn]
  change decide (e ∈ B.cut) = pricedSleeve B.c e
  by_cases member : e ∈ B.cut
  · simp [member,(marked_iff B e).2 member]
  · have off : pricedSleeve B.c e = false := by
      cases h : pricedSleeve B.c e with
      | false => rfl
      | true => exact (member ((marked_iff B e).1 h)).elim
    simp [member,off]

private def displayed (i : Fin a) :=
  RawPaths.render (((D.stock (index i).1).get (index i).2).1,1)

private def decode (G : Network n m) (j : ℕ) : Option (Fin G.nE) :=
  if h : j < Fintype.card (Copies G) then some (((copyId G).symm ⟨j,h⟩).1) else none

private theorem decode_key (G : Network n m) (k : Copies G) :
    decode G (copyId G k).val = some k.1 := by
  simp only [decode,dif_pos (copyId G k).isLt]
  exact congrArg (fun z : Copies G => some z.1) ((copyId G).symm_apply_apply k)

/-- A boundary row names its two end copies. Recover the physical gate
from the endpoint copy, the component vertex set and the cut mask. -/
private def gateAt {G : Network n m} (vertices : Finset (Fin G.nV)) (fallback : Fin G.nV)
    (r : RawPaths.Record) (last : Bool) (decodeId : ℕ → Option (Fin G.nE))
    (mark : Fin G.nE → Bool) : Fin G.nV :=
  match (endpointId r last).bind decodeId with
  | none => fallback
  | some e => let sides := gates vertices e
              if mark e then sides.1 else sides.2

private theorem gateAt_eq (p : End a) :
    gateAt (index p.1).1.val (index p.1).1.minVertex (displayed B D index p.1) p.2 (decode B.G)
        (fun e => (mask B)[e.val]) = (physicalInput B D index).gate p := by
  let arm := D.port (recordEnds B D index p)
  have id : endpointId (displayed B D index p.1) p.2 = some (copyId B.G arm.key).val :=
    physical_id B D index p
  have ends : gates (index p.1).1.val arm.edge = (arm.gate.val,arm.outside) :=
    gates_of_crossing _ arm.joins arm.gate.property arm.exterior
  unfold gateAt
  rw [id]
  simp only [Option.some_bind,decode_key]
  change (if (mask B)[arm.edge.val] then (gates (index p.1).1.val arm.edge).1
    else (gates (index p.1).1.val arm.edge).2) =
    (if pricedSleeve B.c arm.edge then arm.gate.val else arm.outside)
  rw [ends,mask_eq]

/-- All four fields of the reader can be built from numerical tables.
Only malformed or empty rows use the fallback vertex. -/
def fromRows {G : Network n m} (vertices : Fin a → Finset (Fin G.nV))
    (fallback : Fin a → Fin G.nV) (rows : Fin a → RawPaths.Record)
    (original : ℕ → Option (Fin G.nE)) (flags : Vector Bool G.nE) : Input G a where
  rows := rows
  gate p := gateAt (vertices p.1) (fallback p.1) (rows p.1) p.2 original (fun e => flags[e.val])
  original := original
  paid j := ((original j).map fun e => flags[e.val]).getD false

/-- Construct the reader input from the returned cut and the submitted
rows. No recovered segment or minimizing potential is inspected. -/
def cutInput : Input B.G a :=
  fromRows (fun i => (index i).1.val) (fun i => (index i).1.minVertex)
    (displayed B D index) (decode B.G) (mask B)

private theorem cutInput_eq : cutInput B D index = physicalInput B D index := by
  have gatesEq := funext (gateAt_eq B D index)
  have paidEq (j : ℕ) :
      ((decode B.G j).map (fun e => (mask B)[e.val])).getD false =
        (physicalInput B D index).paid j := by
    by_cases h : j < Fintype.card (Copies B.G)
    · simp only [decode,physicalInput,dif_pos h,Option.map_some',Option.getD_some,mask_eq]
    · simp only [decode,physicalInput,dif_neg h,Option.map_none',Option.getD_none]
  unfold cutInput fromRows
  rw [gatesEq,funext paidEq]
  rfl

/-- Half-unit path counts produced by the executable reader on the given
physical endpoint and copy tables. -/
noncomputable abbrev physicalCounts :=
  (physicalInput B D index).countedPaths (physical_valid B D index atom sat)

include dual classes in
theorem physical_optimal (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (interpret 2 (physicalCounts B D index atom sat)) ∧
    OnGrid 2 (interpret 2 (physicalCounts B D index atom sat)) := by
  obtain ⟨feasible,grid⟩ := RawPaths.checkCapacity_sound B.c 2 _
    (physical_countedCapacity B D index atom sat nd)
  have tight := physical_counted_value B D index dual atom sat classes nd
  exact ⟨optimal_of_dual (all_minimizers_price B.c dual).2.1 feasible tight,grid⟩

include dual classes atom sat in
/-- The actual serialized output passes the original integer primal/dual
checker using the same dual certificate as for the parent's LP query. -/
theorem physical_runAll_check (nd : NoSleeves.NoDirect B.c) (ans : Answer B.G)
    (checked : ans.check B.c = true) :
    let A := physicalInput B D index
    A.runAll.any (fun rs => OutputCheck.check B.G B.c 2 rs ans.dualDen ans.lengths) = true := by
  let A := physicalInput B D index
  let ok := physical_valid B D index atom sat
  let ps := A.countedPaths ok
  have opt := (physical_optimal B D index dual atom sat classes nd).1
  have pass := RawPaths.check_counts (by decide : 0 < 2) ps opt ans checked
  have pos : RawPaths.positiveCounts ps = ps := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    rfl
  rw [pos] at pass
  change A.runAll.any _ = true
  rw [A.runAll_render ok]
  exact pass

end WalkTrace

variable {n m : ℕ} {B : Instance n m}

def Instance.componentIndex (B : Instance n m) : FrozenComponentIndex.Index B.G B.c :=
  FrozenComponentIndex.build B.c (fun e => by rw [B.one]; decide) B.cut B.frozen

private def recordIndex (p : Packets B) :=
  B.componentIndex.rowsEquiv (fun U => (p.D.stock U).length)

/-- The literal row table supplied to the frozen reader has at most two
entries per edge of the physical unit instance. -/
theorem Packets.indexed_rows_le (p : Packets B) (nd : NoSleeves.NoDirect B.c) :
    (B.componentIndex.rows (fun U => (p.D.stock U).length)).length ≤ 2 * B.G.nE := by
  have h := WalkTrace.expanded_rows_capacity B p.D (recordIndex p) p.atoms p.sat nd
  simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using h

/-- Number the supplied occurrences in the computed frozen components and
route them back to the parent. Constructing their physical port data still
uses the mathematical description of each local island. -/
def Packets.readCounts (p : Packets B) : Counts B.G :=
  let A := WalkTrace.cutInput B p.D (recordIndex p)
  A.countedPaths (by
    rw [show A = WalkTrace.physicalInput B p.D (recordIndex p) from WalkTrace.cutInput_eq ..]
    exact WalkTrace.physical_valid B p.D (recordIndex p) p.atoms p.sat)

private theorem readCounts_eq (p : Packets B) :
    p.readCounts = WalkTrace.physicalCounts B p.D (recordIndex p) p.atoms p.sat := by
  simp only [Packets.readCounts,WalkTrace.cutInput_eq,WalkTrace.physicalCounts]

theorem Packets.readCounts_correct (p : Packets B) (dual : PinnedDuality B.G)
    (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (interpret 2 p.readCounts) ∧ OnGrid 2 (interpret 2 p.readCounts) := by
  rw [readCounts_eq]
  apply WalkTrace.physical_optimal B p.D (recordIndex p) dual p.atoms p.sat _ nd
  intro r
  exact p.classes r (by rw [p.atoms r]; norm_num)

/-- Applying either construction to the very same local packets gives the
same optimal value; loop erasure can choose different original paths. -/
theorem Packets.readCounts_value (p : Packets B) (dual : PinnedDuality B.G)
    (nd : NoSleeves.NoDirect B.c) :
    value (interpret 2 p.readCounts) = value (sew B dual p.D p.classes p.atoms p.sat) := by
  have old := (sew_correct B dual p.D p.classes p.atoms p.sat nd).1
  have now := (p.readCounts_correct dual nd).1
  exact (old.2 _ now.1).antisymm (now.2 _ old.1)

section Reports

open private packetReport from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenTranscript
variable (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
  (T : (U : Component B.G B.c) → Block B U fallback)
  (report : (U : Component B.G B.c) → Report (T U).graph)
  (accepted : ∀ U, (report U).check (T U).caps = true)

/-- Cache each expanded submission once, indexed by its physical component. -/
private def submittedTable (rows : Component B.G B.c → List RawPaths.Record) :=
  let I := B.componentIndex
  Vector.ofFn (fun i : Fin I.ids.length => (expandRows (rows (I.equiv i))).toArray)

private def tableRow (rows : Component B.G B.c → List RawPaths.Record) (U : Component B.G B.c) :=
  (submittedTable B rows)[(B.componentIndex.equiv.symm U).val]

private abbrev submitted := tableRow B (fun U => (report U).rows)

private theorem submitted_eq (U : Component B.G B.c) :
    submitted B T report U = (expandRows (report U).rows).toArray := by
  simp [submitted,tableRow,submittedTable]
  exact congrArg (fun U => expandRows (report U).rows) (B.componentIndex.equiv.apply_symm_apply U)

private abbrev rawIndex := B.componentIndex.rowsEquiv (fun U => (submitted B T report U).size)

private def blockRows (I : FrozenComponentIndex.Index B.G B.c)
    (table : Vector (Array RawPaths.Record) I.ids.length) (U : Component B.G B.c) :=
  table[(I.equiv.symm U).val]'(I.equiv.symm U).isLt

private def entry (data : Component B.G B.c → Array RawPaths.Record)
    (r : (U : Component B.G B.c) × Fin (data U).size) := (data r.1)[r.2.val]'r.2.isLt

/-- Untyped serialized rows are the only local data read by the parent. -/
def rowsInput (rows : Component B.G B.c → List RawPaths.Record) :=
  let index := B.componentIndex
  let table := submittedTable B rows
  let data := blockRows B index table
  let idx := index.rowsEquiv (fun U => (data U).size)
  WalkTrace.fromRows (G:=B.G) (fun i => (idx i).1.val) (fun i => (idx i).1.minVertex)
    (fun i => entry B data (idx i)) (WalkTrace.decode B.G) (WalkTrace.mask B)

private abbrev rawInput := rowsInput B (fun U => (report U).rows)

private noncomputable abbrev fromReports := records B T (fun U => (report U).counts)

include accepted in
private theorem submitted_length (U : Component B.G B.c) :
    (submitted B T report U).size = ((fromReports B T report).stock U).length := by
  rw [submitted_eq, List.size_toArray,←submitted_rows B T report accepted,List.length_map]

private noncomputable def acceptedIndex :=
  (rawIndex B T report).trans (Equiv.sigmaCongrRight
    (fun U => finCongr (submitted_length B T report accepted U)))

private theorem submitted_at (U : Component B.G B.c) (j : Fin (submitted B T report U).size) :
    (submitted B T report U)[j.val] =
      RawPaths.render ((((fromReports B T report).stock U).get
        (j.cast (submitted_length B T report accepted U))).1,1) := by
  have h := submitted_rows B T report accepted U
  have eq : (((fromReports B T report).stock U).map (fun z => RawPaths.render (z.1,1))).toArray =
      submitted B T report U := (congrArg List.toArray h).trans (submitted_eq B T report U).symm
  have len := submitted_length B T report accepted U
  have inRange : j.val < ((fromReports B T report).stock U).length := len ▸ j.isLt
  have same := congrArg (fun ar => ar[j.val]?) eq
  simpa [Array.getElem?_eq_getElem,j.isLt,inRange,List.get_eq_getElem] using same.symm

private theorem rawInput_eq :
    rawInput B T report = WalkTrace.cutInput B (fromReports B T report)
      (acceptedIndex B T report accepted) := by
  let idx := rawIndex B T report
  have same : (fun i => (submitted B T report (idx i).1)[(idx i).2.val]) =
      WalkTrace.displayed B (fromReports B T report) (acceptedIndex B T report accepted) := by
    funext i
    exact submitted_at B T report accepted _ _
  exact congrArg (fun rows => WalkTrace.fromRows (G:=B.G) (fun i => (idx i).1.val)
    (fun i => (idx i).1.minVertex) rows (WalkTrace.decode B.G) (WalkTrace.mask B)) same

include accepted dual in
theorem reportInput_valid : (rowsInput B (fun U => (report U).rows)).valid = true := by
  change (rawInput B T report).valid = true
  rw [rawInput_eq B T report accepted,WalkTrace.cutInput_eq]
  let p := packetReport B dual T report accepted
  exact WalkTrace.physical_valid B p.D _ p.atoms p.sat

/-- The executable reader obtains each row directly from the submitted table.
Certificates are used only to prove that every recovered journey is valid. -/
def readReports (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
    (T : (U : Component B.G B.c) → Block B U fallback)
    (report : (U : Component B.G B.c) → Report (T U).graph)
    (accepted : ∀ U, (report U).check (T U).caps = true) : Counts B.G :=
  (rawInput B T report).countedPaths (reportInput_valid B dual T report accepted)

theorem readReports_correct (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (interpret 2 (readReports B dual T report accepted)) ∧
      value (interpret 2 (readReports B dual T report accepted)) =
        value (joinReports B dual T report accepted) := by
  let p := packetReport B dual T report accepted
  let idx := acceptedIndex B T report accepted
  have same : readReports B dual T report accepted = WalkTrace.physicalCounts B p.D idx p.atoms p.sat := by
    simp only [readReports,rawInput_eq B T report accepted,WalkTrace.cutInput_eq,WalkTrace.physicalCounts]
    rfl
  have opt := (WalkTrace.physical_optimal B p.D idx dual p.atoms p.sat
    (fun r => p.classes r (by rw [p.atoms r]; norm_num)) nd).1
  rw [same]
  have old := (joinReports_correct B dual T report accepted nd).1
  exact ⟨opt,(opt.2 _ old.1).antisymm' (old.2 _ opt.1)⟩

end Reports

end Multiflow.DoubleClique.Island.Frozen
