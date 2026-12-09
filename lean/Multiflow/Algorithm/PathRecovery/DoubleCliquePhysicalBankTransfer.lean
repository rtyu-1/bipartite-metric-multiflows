import Multiflow.Center.Matchings.DoubleCliquePhysicalEventRoles

/-! Positive sleeve flow out of a selected root-facing stock record goes
entirely to successor banks. The transition matrix therefore has its
prescribed row mass without any source/sink balance assumption. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve)

include crossings in
theorem no_center_after_exit (i : D.Record) {flip blue : Bool} {s : Terminal n m}
    (bank : D.chosenKind classify i = some (.bank flip blue s)) :
    M.centerInput (D.bankOwner (D.chosenKind classify) false)
      (D.bankOwner (D.chosenKind classify) true) i = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  split
  · rename_i out
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i noBank
      by_contra nz
      have pos := lt_of_le_of_ne (M.traffic_nonnegative b a) (Ne.symm nz)
      rw [M.traffic_symmetric b a] at pos
      obtain ⟨_,_,entry,_⟩ := D.enter_after_exit M classify crossings a b pos i bank out
      rw [entry] at noBank
      contradiction
    · rfl
  · rfl

include crossings in
theorem exit_row (i : D.Record) {flip blue : Bool} {s : Terminal n m}
    (bank : D.chosenKind classify i = some (.bank flip blue s))
    (marked : sleeve (D.port (D.endAt i (!flip))).edge = true) :
    (∑ j, M.between (D.bankOwner (D.chosenKind classify) true)
      (D.bankOwner (D.chosenKind classify) false) i j) = D.recordMass i := by
  have eq := D.physical_row (D.chosenKind classify) M i bank marked
  rwa [D.no_center_after_exit M classify crossings i bank,zero_add] at eq

theorem SleeveMatching.between_witness {I : Type} [DecidableEq I]
    (send receive : D.MarkedEnd sleeve → Option I) {i j : I} (pos : 0 < M.between send receive i j) :
    ∃ a b, send a = some i ∧ receive b = some j ∧ 0 < M.traffic a b := by
  have hasPos {A : Type} [Fintype A] (f : A → ℝ) (p : 0 < ∑ a, f a) : ∃ a, 0 < f a := by
    by_contra! all
    exact (not_le_of_gt p) (Finset.sum_nonpos (fun a _ => all a))
  obtain ⟨b,hb⟩ := hasPos _ pos
  by_cases recv : receive b = some j
  · simp only [recv,if_true] at hb
    obtain ⟨a,ha⟩ := hasPos _ hb
    by_cases src : send a = some i
    · exact ⟨a,b,src,recv,by simpa [src] using ha⟩
    · simp [src] at ha
  · simp [recv] at hb

theorem regions_disjoint (a b : D.MarkedEnd sleeve) (p : 0 < M.traffic a b) :
    Disjoint (zeroComponent G c (baseVertex a.val.1)) (zeroComponent G c (baseVertex b.val.1)) := by
  obtain ⟨_,out,_⟩ := M.traffic_physical a b p
  apply Finset.disjoint_left.mpr
  intro v hv₁ hv₂
  have eq := (zeroComponent_eq_of_mem hv₁).symm.trans (zeroComponent_eq_of_mem hv₂)
  have back : b.val.1.val = a.val.1.val :=
    (baseVertex_eq _).trans (eq.symm.trans (baseVertex_eq _).symm)
  apply (D.port a.val).exterior
  rw [out]
  exact back.le (D.port b.val).gate.property

abbrev BankState (kind : D.Record → Option (SegmentKind n m)) :=
  {z : D.Record × Bool × Bool × Terminal n m // kind z.1 = some (.bank z.2.1 z.2.2.1 z.2.2.2)}

variable {kind : D.Record → Option (SegmentKind n m)}

noncomputable def bankBase (i : D.BankState kind) : Fin G.nV := baseVertex i.val.1.1
def bankRoot (i : D.BankState kind) : Terminal n m := i.val.2.2.2
noncomputable def bankSegment (i : D.BankState kind) : Segment G (zeroComponent G c (D.bankBase i)) :=
  (D.islandSegment i.val.1).orient i.val.2.1
noncomputable def bankHeight (i : D.BankState kind) := rootHeight c (D.bankRoot i) (D.bankBase i)

include crossings in
/-- Any strictly positive entry of the grouped matrix constructs its
native sleeve step, including endpoint, common root and strict height
drop, directly from the two participating actual stock records. -/
noncomputable def positive_bank_step (i j : D.BankState (D.chosenKind classify))
    (p : 0 < M.between (D.bankOwner (D.chosenKind classify) true)
      (D.bankOwner (D.chosenKind classify) false) i.val.1 j.val.1) :
    {link : PortMatch D.bankBase D.bankSegment D.bankRoot D.bankHeight i //
      link.target D.bankBase D.bankSegment D.bankRoot D.bankHeight = some j} := by
  classical
  apply Classical.choice
  let w := M.between_witness D _ _ p
  choose a b send receive flow using w
  have ai := (D.owner_at _ true a _ (!i.val.2.1) (by simp [i.property,selectedSide])).mp send
  have bj := (D.owner_at _ false b _ j.val.2.1 (by simp [j.property,selectedSide])).mp receive
  obtain ⟨f,tag,_,height⟩ := D.enter_after_exit M classify crossings a b flow _ i.property send
  have recB : D.recordOf b.val = j.val.1 := congrArg D.recordOf bj
  rw [recB] at tag
  have ids := SegmentKind.bank.inj (Option.some.inj (j.property.symm.trans tag))
  have comps := D.regions_disjoint M a b flow
  have baseA : a.val.1 = i.val.1.1 := congrArg Sigma.fst ai
  have baseB : b.val.1 = j.val.1.1 := congrArg Sigma.fst bj
  rw [baseA,baseB] at comps
  have exitKey : (D.bankSegment i).last.key = (D.port a.val).key := by
    rw [ai,← D.port_map (D.endAt i.val.1 (!i.val.2.1)) (fun _ u => u.key)]
    cases h : i.val.2.1 <;> simp [bankSegment,Segment.orient,h,liftedPort,endAt,recordOf,Segment.arm,Segment.reverse]
  have into : (D.bankSegment j).first.key = (D.port b.val).key := by
    rw [bj,← D.port_map (D.endAt j.val.1 j.val.2.1) (fun _ u => u.key)]
    cases h : j.val.2.1 <;> simp [bankSegment,Segment.orient,h,liftedPort,endAt,recordOf,Segment.arm,Segment.reverse]
  refine ⟨⟨.sleeve j comps (exitKey.trans ((M.traffic_physical a b flow).1.trans into.symm)) ids.2.2 ?_,rfl⟩⟩
  have edge : (D.bankSegment i).last.edge = (D.port a.val).edge := congrArg Prod.fst exitKey
  rw [baseB] at height
  change cutLength c _ + rootHeight c j.val.2.2.2 (baseVertex j.val.1.1) =
    rootHeight c i.val.2.2.2 (baseVertex i.val.1.1)
  rw [edge,ids.2.2,Nat.add_comm]
  exact height.symm

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
