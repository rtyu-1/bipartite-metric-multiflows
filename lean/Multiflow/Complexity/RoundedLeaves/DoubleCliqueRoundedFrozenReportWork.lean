import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafRates
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget

/-! The rounded pairing and readback charges for each compacted physical
island. Only its retained vertices and edges contribute pairing iterations. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenPhysical
open GeneratorAssembly Frozen CompactEdges OptimizedPricing
open Frozen.LocalReports hiding unitCenterMeasured
open private unitRed unitBlue unitCenterMeasured compactCenter centerOn midpointOn indexedReport
  from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
open private RoundedLeafWork.roads RoundedLeafWork.allowance from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
open private restore_bound from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenCompactSolve
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
open private slots_fit compactSlots from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
open private pooled_price doubledCeiling from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
open private scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open RoundedLeafWork (rate rate_mono)
variable {n m r : ℕ} {G : Network n m}

private theorem square_work [NeZero r] (Q : Network 2 r) (c : Fin Q.nE → ℕ)
    (unit : ∀e,c e≤1) (eu : InnerEuler Q c) (eight : DegreeEight Q c)
    (base : ℕ) (same : scalar Q c=base) (s : ℕ) (fit : 1+9*Q.nV+264*Q.nE≤s) :
    (RoundedMidpointLeaf.square Q c unit eu base same).ops ≤ (2+3*s)*rate s := by
  apply (RoundedRoadWork.square_cost Q c unit eu base same).trans
  split
  · exact (RoundedLeafWork.roads Q s (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  · let H := BoundedReduction.child c eu
    have mass : ∑e,c e ≤ Q.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit i)).trans_eq (by simp)
    have size := BoundedReduction.child_size_of_ordinary_degree (G:=Q) c eu 8 eight
    change H.nV+H.nE≤3*Q.nV+(10*8+8)*∑e,c e at size
    have fitH : 1+3*H.nV+H.nE≤s := by omega
    have first := RoundedLeafWork.allowance H (u:=1+H.nV+H.nE) le_rfl (by omega : 1+H.nV+H.nE≤s)
    have last := RoundedLeafWork.roads H s fitH
    exact (Nat.add_le_add first last).trans_eq (by ring)

private theorem red_bound (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (eight : DegreeEight G c) (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) :
    (unitRed hm c unit eu sat a half).ops ≤ (2+3*slots G)*rate (slots G) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  have degreeBound : DegreeEight Q c := Pooling.ordinary_degrees G tag c (fun d => d≤8) (by decide) eight
  have vertices : Q.nV = G.nV+2+m := by simp [Q,Pooling.network,Terminal,Nat.add_assoc]
  have room : 1+9*Q.nV+264*Q.nE≤slots G := by
    rw [vertices]
    change 1+9*(G.nV+2+m)+264*G.nE≤1+9*(G.nV+n+m+2)+264*G.nE
    omega
  exact square_work Q c unit (Pooling.innerEuler G tag c eu) degreeBound (doubledCeiling G c) (pooled_price hm c sat a half) _ room

/-- Counts every scalar call made by the two-pole center solver, including
the extra pricing of the normalized graph when a switch is required. -/
theorem center_ops (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owner : HasOwner G c) (eight : DegreeEight G c) :
    (unitCenterMeasured hn hm c unit eu sat owner).ops ≤
      (2+3*slots G)*rate (slots G) := by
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

private theorem small_ops (Q : Network 2 2) (c : Fin Q.nE → ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (eight : DegreeEight Q c) :
    (RoundedMidpointLeaf.unitSmallMeasured Q c unit eu).ops≤(3+3*slots Q)*rate (slots Q) := by
  let s := slots Q
  have fit : 1+9*Q.nV+264*Q.nE≤s := by dsimp [s,slots];omega
  have initial := (RoundedPositiveCalls.labels_cost (G:=Q) (by decide) (by decide) c (fun e => (unit e).trans (by omega))).trans
    (RoundedLeafWork.allowance Q le_rfl (by omega : 1+Q.nV+Q.nE≤s))
  change (RoundedScalar.report (by decide) (by decide) c).ops≤rate s at initial
  have rest := square_work Q c unit eu eight (RoundedScalar.report (by decide) (by decide) c).value.2 (RoundedScalar.scalar_value _ _ _).symm s fit
  exact (Nat.add_le_add initial rest).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
private theorem compact_center_ops (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (eight : DegreeEight G c) (s S : Nat)
    (small : 300*(1+(graph G c).nE)≤s) (room : s≤S) (banks : n+m≤S) (original : 1+G.nV+G.nE≤S) :
    (compactCenter hn hm c unit eu sat owns).ops ≤ 128*s*rate S := by
  let Q := graph G c
  let table := ActiveTerminals.prepare Q 1 1
  let T : ActiveTerminals.View Q := table.value
  let one := fun _ : Fin Q.nE => 1
  have bound := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans bound.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans bound.2
  have eightT : DegreeEight T.graph one := fun v ord => (T.degree_eq one v) ▸
    degree_eight c eight (T.vertex v) ((T.ordinary v).mp ord)
  have main := center_ops (G:=T.graph) red blue one (fun _=>le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns)) eightT
  have size : T.graph.nV≤2*Q.nE+1+1 := ActiveTerminals.size_bound Q 1 1
  have roots : T.red+T.blue≤T.graph.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective T.graph.terminal T.graph.terminal_injective
  have cap : slots T.graph≤s := by
    change 1+9*(T.graph.nV+T.red+T.blue+2)+264*Q.nE≤s
    change 300*(1+Q.nE)≤s at small
    omega
  have short : 2*Q.nE+1+1+1≤s := by change 300*(1+Q.nE)≤s at small;omega
  have sPos : 0<s := by omega
  have linear : S≤rate S := by
    have sq := RoundedLeafWork.square_le_rate S
    have pow : S≤S^2 := by simpa using Nat.pow_le_pow_right (by omega : 1≤S) (by decide : 1≤2)
    omega
  have prep := ActiveTerminals.prepare_ops Q 1 1
  have setup : table.ops≤32*s*rate S := by
    change table.ops ≤ 24*(2*Q.nE+1+1+1)^2+8*(n+m)*(2*Q.nE+1+1+1) at prep
    calc
      table.ops ≤ _ := prep
      _ ≤ 24*s*(rate S)+8*(rate S)*s := by
        rw [pow_two,←Nat.mul_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ short) (short.trans (room.trans linear)))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (banks.trans linear)) short)
      _ = _ := by ring
  have mainBound := main.trans (Nat.mul_le_mul (by omega : 2+3*slots T.graph≤5*s)
    (rate_mono (cap.trans room)))
  have live : Q.nE≤s := by change 300*(1+Q.nE)≤s at small;omega
  let sub := unitCenterMeasured (G:=T.graph) red blue one (fun _=>le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns))
  have tagCost := T.restoreCharge_bound one (fun _=>le_rfl) sub.value
  have tagUpper : 8*sub.value.val.rows.length+2≤28*s*rate S := by
    have first : 22*Q.nE+6≤28*s := by omega
    exact (tagCost.trans first).trans (Nat.le_mul_of_pos_right _ (by omega))
  change table.ops+sub.ops+(8*sub.value.val.rows.length+2)+(UnitEdgeReport.measured G c unit _).ops≤128*s*rate S
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add setup mainBound) tagUpper)
    ((restore_bound c unit _ s S live sPos original).trans (Nat.mul_le_mul_left _ (RoundedLeafWork.search_price S)))).trans
  nlinarith

private theorem compact_midpoint_ops (G : Network 2 2) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (eight : DegreeEight G c) (s S : Nat) (small : slots (graph G c)≤s) (room : s≤S)
    (original : 1+G.nV+G.nE≤S) :
    (RoundedMidpointLeaf.compactMidpoint G c unit eu).ops ≤ 128*s*rate S := by
  let Q := graph G c
  have paid := small_ops Q (fun _=>1) (fun _=>le_rfl) (UnitCopyRead.innerEuler G c eu)
    (degree_eight c eight)
  change slots Q≤s at small
  have pos : 1≤slots Q := by unfold slots;omega
  have main := paid.trans (Nat.mul_le_mul (by omega : 3+3*slots Q≤6*s) (rate_mono (small.trans room)))
  have live : Q.nE≤s := by change slots Q≤s at small; unfold slots at small;omega
  change _+(UnitEdgeReport.measured G c unit _).ops≤128*s*rate S
  apply (Nat.add_le_add main ((restore_bound c unit _ s S live (pos.trans small) original).trans (Nat.mul_le_mul_left _ (RoundedLeafWork.search_price S)))).trans
  nlinarith

open CutParity
open Frozen.PhysicalBlock hiding indexedReport
variable {B : Frozen.Instance n m} {U : Component B.G B.c} {fallback : Terminal n m}

private theorem centerOn_ops {p q} {G : Network p q} (hn : 0<p) (hm : 0<q) (H : Network p q)
    (d : Fin H.nE→ℕ) (h : H=G) {c : Fin G.nE→ℕ} (hc : HEq d c) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owns : HasOwner G c) :
    (centerOn hn hm H d h hc unit eu sat owns).ops=(compactCenter hn hm c unit eu sat owns).ops := by
  cases h; cases hc; rfl

private theorem midpointOn_ops {G : Network 2 2} (H : Network 2 2)
    (d : Fin H.nE→ℕ) (h : H=G) {c : Fin G.nE→ℕ} (hc : HEq d c) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) :
    (midpointOn H d h hc unit eu).ops=(RoundedMidpointLeaf.compactMidpoint G c unit eu).ops := by
  cases h; cases hc; rfl

/-- The setup and solve are the two charges recorded for this actual block. -/
theorem indexed_cost (normal : UnitFour B.G B.c) (hn : 2≤n) (hm : 2≤m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c,f.val U.minVertex=.center) → HasOwner P.graph P.caps) :
    (indexedReport (by omega) (by omega) P owned).1.ops≤128*compactSlots P*rate (compactScope B.G) ∧
    (indexedReport (by omega) (by omega) P owned).2≤64*(1+B.G.nV+B.G.nE)^2 := by
  have fits := slots_fit hn hm P
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    have roots : n+m≤B.G.nV := by
      simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
    have banks : n+m≤compactScope B.G := by unfold compactScope;omega
    have sat := P.center_saturates (pinned_minmax B.G (by omega) (by omega)) rfl
    constructor
    · change (centerOn (by omega : 0<n) (by omega : 0<m) I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler sat (owned h)).ops≤_
      rw [centerOn_ops]
      exact compact_center_ops (G:=P.graph) (by omega : 0<n) (by omega : 0<m) P.caps P.unit P.innerEuler sat
        (owned h) (degree_eight normal P) (compactSlots P) _ (by unfold compactSlots;omega) fits.1 banks fits.2
    · exact I.setupBound
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    have vertices : (CompactEdges.graph P.graph P.caps).nV=U.val.card+4 := by
      change P.graph.nV=U.val.card+4
      simp [P,PhysicalBlock.graph,localNetwork,LocalVertex,Terminal]
    have bound : slots (CompactEdges.graph P.graph P.caps)≤compactSlots P := by
      change 1+9*((CompactEdges.graph P.graph P.caps).nV+2+2+2)+264*(CompactEdges.graph P.graph P.caps).nE≤_
      rw [vertices]
      unfold compactSlots
      omega
    constructor
    · change (midpointOn I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler).ops≤_
      rw [midpointOn_ops]
      exact compact_midpoint_ops P.graph P.caps P.unit P.innerEuler (degree_eight normal P) (compactSlots P) _ bound fits.1 fits.2
    · exact I.setupBound

end Multiflow.DoubleClique.Island.RoundedFrozenPhysical
