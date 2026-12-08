import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalBankTransfer
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly

/-! A pair of matched bank entrances determines a central seam on its
actual physical edge, with the two original terminal roots as endpoints. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

/-- Reading any field of a bank's oriented first arm gives exactly the
same result as reading it at the marked entrance of its stock record. -/
theorem bank_entry_map {X : Type*} (i : D.BankState (D.chosenKind classify))
    (a : D.MarkedEnd sleeve) (entry : D.bankOwner (D.chosenKind classify) false a = some i.val.1)
    (f : (U : Finset (Fin G.nV)) → Arm G U → X) :
    f _ (D.bankSegment i).first = f _ (D.port a.val) := by
  have eq := (D.owner_at _ false a _ i.val.2.1 (by simp [i.property,selectedSide])).mp entry
  rw [eq,← D.port_map (D.endAt i.val.1 i.val.2.1) f]
  cases h : i.val.2.1 <;>
    simp [bankSegment,bankBase,Segment.orient,h,liftedPort,endAt,recordOf,Segment.arm,Segment.reverse]

private theorem entry_data (i : D.BankState (D.chosenKind classify)) :
    terminalBlue (D.bankRoot i) = (D.bankSegment i).first.blue ∧
      (D.bankSegment i).first.role c (D.bankSegment i).first.blue = some (.away (D.bankRoot i)) := by
  have tag := i.property
  unfold chosenKind at tag
  split at tag
  · rename_i pos
    have valid := (classify i.val.1 pos).kind_valid
    rw [Option.some.inj tag] at valid
    obtain ⟨head,_,root,entry,_⟩ := valid
    change (D.bankSegment i).first.blue = i.val.2.2.1 at head
    exact ⟨root.trans head.symm,head.symm ▸ entry⟩
  · contradiction

private theorem two_away {T : Type} {s t : T} {L N : ℕ} {du dv : T → ℕ}
    (h : SleeveEnds L N du dv (some (.away s)) (some (.away t))) :
    s ≠ t ∧ du s + L + dv t = 2*N := by
  cases h with | seam _ _ ne len => exact ⟨ne,len⟩

private theorem dist_of_distinct_color_mates {s t : Terminal n m}
    (color : terminalBlue s = terminalBlue t) (ne : s ≠ t) : dist s t = 2 := by
  cases s <;> cases t <;> simp_all [dist,terminalBlue]

theorem matched_entry_geometry (crossings : D.HasCrossings sleeve)
    (i j : D.BankState (D.chosenKind classify)) (a b : D.MarkedEnd sleeve) (flow : 0 < M.traffic a b)
    (left : D.bankOwner (D.chosenKind classify) false a = some i.val.1)
    (right : D.bankOwner (D.chosenKind classify) false b = some j.val.1) :
    D.bankRoot i ≠ D.bankRoot j ∧ dist (D.bankRoot i) (D.bankRoot j) = 2 ∧
    Disjoint (zeroComponent G c (D.bankBase i)) (zeroComponent G c (D.bankBase j)) ∧
    (D.bankSegment i).first.key = (D.bankSegment j).first.key ∧
    D.bankHeight i + cutLength c (D.bankSegment i).first.edge + D.bankHeight j =
      cutScale G c * dist (D.bankRoot i) (D.bankRoot j) := by
  have ia := (D.owner_at _ false a _ i.val.2.1 (by simp [i.property,selectedSide])).mp left
  have jb := (D.owner_at _ false b _ j.val.2.1 (by simp [j.property,selectedSide])).mp right
  have ui : a.val.1 = i.val.1.1 := congrArg Sigma.fst ia
  have uj : b.val.1 = j.val.1.1 := congrArg Sigma.fst jb
  have disj := D.regions_disjoint M a b flow
  rw [ui,uj] at disj
  have keys := (M.traffic_physical a b flow).1
  have same := (D.bank_entry_map classify i a left (fun _ u => u.key)).trans
    (keys.trans (D.bank_entry_map classify j b right (fun _ u => u.key)).symm)
  have color : (D.bankSegment i).first.blue = (D.bankSegment j).first.blue := by
    rw [D.bank_entry_map classify i a left (fun _ u => u.blue),
      D.bank_entry_map classify j b right (fun _ u => u.blue),
      (D.port a.val).blue_on_sleeve (good _ a.property).1,
      (D.port b.val).blue_on_sleeve (good _ b.property).1]
    exact congrArg (!·) (congrArg Prod.snd keys)
  let P (U : Finset (Fin G.nV)) (u : Arm G U) :=
    ∃ s t, Crossing c u.blue u.edge u.gate.val u.outside s t
  have atArm : P _ (D.bankSegment i).first := by
    rw [D.bank_entry_map classify i a left P]
    exact crossings a
  obtain ⟨_,_,cross⟩ := atArm
  obtain ⟨ci,ri⟩ := D.entry_data classify i
  obtain ⟨cj,rj⟩ := D.entry_data classify j
  have geo := cross.sleeveEnds
  have other : (D.bankSegment j).first.role c (D.bankSegment i).first.blue =
      some (.away (D.bankRoot j)) := by rw [color]; exact rj
  rw [(D.bankSegment i).first.reverse_role (D.bankSegment j).first disj same,other] at geo
  unfold Arm.role at ri
  rw [ri] at geo
  obtain ⟨apart,len⟩ := two_away geo
  have dt := dist_of_distinct_color_mates (ci.trans (color.trans cj.symm)) apart
  refine ⟨apart,dt,disj,same,?_⟩
  rw [((D.bankSegment i).first.opposite (D.bankSegment j).first disj same).1,
    height_on_island c (D.bankSegment i).first.gate.property,
    height_on_island c (D.bankSegment j).first.gate.property] at len
  rw [dt,Nat.mul_comm]
  exact len

/-- The physical sleeve itself is the middle walk of the matched banks. -/
noncomputable def matched_entry_seam (crossings : D.HasCrossings sleeve)
    (i j : D.BankState (D.chosenKind classify)) (a b : D.MarkedEnd sleeve) (flow : 0 < M.traffic a b)
    (left : D.bankOwner (D.chosenKind classify) false a = some i.val.1)
    (right : D.bankOwner (D.chosenKind classify) false b = some j.val.1) :
    CenterRecord D.bankBase D.bankSegment D.bankHeight i j
      (cutScale G c * dist (D.bankRoot i) (D.bankRoot j)) := by
  obtain ⟨_,_,disj,same,len⟩ := D.matched_entry_geometry M classify crossings i j a b flow left right
  exact .seam disj same len

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
