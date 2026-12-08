import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
import Multiflow.Existence.Reductions.DoubleCliqueNormalizationSize

/-! Scalar-query work of the computed frozen block reports. The two copies
of each original unit edge give ordinary degree at most eight. Only ordinary
vertices enter the quadratic switch construction, so the normalized leaf
still occupies linearly many physical slots. -/
namespace Multiflow.DoubleClique.Island.Frozen.LocalReports

open OptimizedPricing TwoSide.SmallPartDriver
open private squareSmall from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
open private unitRed unitBlue from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
variable {n m r : ℕ} {G : Network n m}

def slots (G : Network n m) := 1+9*(G.nV+n+m+2)+264*G.nE

private abbrev fee (s : Nat) := PersistentCost.query s * ForkPhaseSchedule.multiplier s

private theorem fee_mono {s t : Nat} (le : s≤t) : fee s≤fee t :=
  Nat.mul_le_mul (PersistentCost.query_mono le) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 le) 1) 4))

abbrev DegreeEight (G : Network n m) (c : Fin G.nE → ℕ) :=
  ∀ v, (∀ t, v≠G.terminal t) → degree G c v≤8

private theorem road_bound [NeZero r] (Q : Network 2 r) (c : Fin Q.nE → Nat)
    (unit : ∀e,c e≤1) (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c)
    (base : Nat) (agree : BoundedQuery.value (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) c=base)
    (s : Nat) (fits : 1+3*Q.nV+Q.nE≤s) :
    (squareSmall Q c unit eu four base agree).ops ≤ 3*s * fee s := by
  have h := MidpointSquareWork.scalarOps_bound Q c base
  change (MidpointSquareWork.solve Q c base).ops ≤ 3*s*fee s
  rw [←Nat.mul_assoc] at h
  exact h.trans (Nat.mul_le_mul (by omega) (fee_mono fits))

set_option maxHeartbeats 1200000 in
private theorem square_bound [NeZero r] (Q : Network 2 r) (c : Fin Q.nE → Nat)
    (unit : ∀e,c e≤1) (eu : InnerEuler Q c) (eight : DegreeEight Q c)
    (base : Nat) (agree : BoundedQuery.value (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) c=base)
    (s : Nat) (fits : 1+9*Q.nV+264*Q.nE≤s) :
    (MidpointGridLeaf.square Q c unit eu base agree).ops ≤ (1+3*s)*fee s := by
  unfold MidpointGridLeaf.square
  split
  · exact (road_bound Q c unit eu _ base agree s (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  · let H := BoundedReduction.child c eu
    let b := BoundedReduction.capacity c eu
    have normal := BoundedReduction.child_normal eu
    have mass : ∑ e,c e ≤ Q.nE :=
      (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => unit e)).trans_eq (by simp)
    have size := BoundedReduction.child_size_of_ordinary_degree (G:=Q) c eu 8 eight
    change H.nV+H.nE ≤ 3*Q.nV+(10*8+8)*∑ e,c e at size
    have within : 1+3*H.nV+H.nE≤s := by omega
    let query := BoundedQuery.scalarReport (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    have first : query.ops ≤ fee s :=
      scalar_le (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) H b normal.1 (by omega) (le_refl s)
    have even : InnerEuler H b := fun v o => (normal.2 v o).symm ▸ (by decide : Even (4 : Nat))
    have four : MidpointGridLeaf.Four H b := fun v o => (normal.2 v o).le
    have agrees : BoundedQuery.value (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b=query.value :=
      (BoundedQuery.scalarReport_value _ _ b).symm
    have tail := road_bound H b normal.1 even four query.value agrees s within
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add first tail

private theorem red_bound (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (eight : DegreeEight G c) (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) :
    (unitRed hm c unit eu sat a half).ops ≤ (1+3*slots G)*fee (slots G) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  have degreeBound : DegreeEight Q c := Pooling.ordinary_degrees G tag c (fun d => d≤8) (by decide) eight
  have vertices : Q.nV = G.nV+2+m := by simp [Q,Pooling.network,Terminal,Nat.add_assoc]
  have room : 1+9*Q.nV+264*Q.nE≤slots G := by
    rw [vertices]
    change 1+9*(G.nV+2+m)+264*G.nE≤1+9*(G.nV+n+m+2)+264*G.nE
    omega
  exact square_bound Q c unit (Pooling.innerEuler G tag c eu) degreeBound _ _ _ room

/-- Counts every scalar call made by the two-pole center solver, including
the extra pricing of the normalized graph when a switch is required. -/
theorem unitCenter_scalarOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owner : HasOwner G c) (eight : DegreeEight G c) :
    (unitCenterMeasured hn hm c unit eu sat owner).ops ≤
      (1+3*slots G)*(PersistentCost.query (slots G)*ForkPhaseSchedule.multiplier (slots G)) := by
  unfold unitCenterMeasured
  dsimp only
  split
  · rename_i a hit
    exact red_bound hm c unit eu eight sat a.val a.property
  · rename_i b hit
    let D := swapParts G
    have other : DegreeEight D.network c := by
      intro v h
      exact eight v (fun t eq => h t.swap (by cases t <;> simpa using eq))
    have same : slots D.network=slots G := by simp [slots,D,swapParts,Padding.network,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [←same]
    have swapped : Saturates D.network c := by
      obtain ⟨F,valid,paired⟩ := sat
      have vf := (D.feasible c F).mpr valid
      refine ⟨D.stock F,vf,(ceiling_iff_saturated vf).mp ?_⟩
      rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr paired]
    exact red_bound (G:=D.network) hn c unit (D.innerEuler c eu) other swapped b.val b.property

/-- Midpoints pay once for their shared physical labels and then for the
actual pairing queries, including any four-valent normalization. -/
theorem unitSmall_scalarOps (Q : Network 2 2) (c : Fin Q.nE → Nat) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (eight : DegreeEight Q c) :
    (unitSmallMeasured Q c unit eu).ops ≤
      (2+3*slots Q)*(PersistentCost.query (slots Q)*ForkPhaseSchedule.multiplier (slots Q)) := by
  let s := slots Q
  have room : 1+9*Q.nV+264*Q.nE≤s := by dsimp [s,slots];omega
  have first := scalar_le (G:=Q) (by decide) (by decide) c unit (by omega : 1+Q.nV+Q.nE≤s) (le_refl s)
  have rest := square_bound Q c unit eu eight _ rfl s room
  change (BoundedQuery.scalarReport (G:=Q) (by decide) (by decide) c).ops+
      (MidpointGridLeaf.square Q c unit eu _ rfl).ops ≤ (2+3*s)*fee s
  calc
    _ ≤ fee s+(1+3*s)*fee s := Nat.add_le_add first rest
    _ = _ := by ring

end Multiflow.DoubleClique.Island.Frozen.LocalReports
