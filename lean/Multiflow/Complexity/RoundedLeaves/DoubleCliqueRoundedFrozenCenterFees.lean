import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareVisits

/-! After a frozen block chooses its physical owner, its two-pole graph uses
the inherited starting value and pays exactly for the reached road queries.
Compaction and row restoration preserve these cost differences. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenPhysical

open AlgorithmArithmeticSparse GeneratorAssembly Frozen CompactEdges
open LocalReports hiding unitCenterMeasured
open RoundedMidpointLeaf (SquareFee AnySquareFee)
open private unitRed unitBlue unitCenterMeasured compactCenter centerOn from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
open private doubledCeiling pooled_price from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
open private liftRows from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports

variable {n m : ℕ} {G : Network n m}

def redFee (hm : 0<m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c) (a : Fin n) (fee : SquareFee m) : ℕ :=
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  ((RoundedMidpointLeaf.Visits.square Q c (Pooling.innerEuler G tag c eu) (doubledCeiling G c)).map
    (fun q => fee q.1 q.2)).sum

def centerFee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c)
    (owns : HasOwner G c) (fee : AnySquareFee) : ℕ :=
  match chooseOwner c owns with
  | .inl a => redFee hm c eu a.val fee
  | .inr b => redFee (G:=(swapParts G).network) hn c ((swapParts G).innerEuler c eu) b.val fee

private theorem red_fee (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) (fee : SquareFee m) :
    (unitRed hm c u eu sat a half fee).value=(unitRed hm c u eu sat a half).value ∧
    (unitRed hm c u eu sat a half fee).ops=(unitRed hm c u eu sat a half).ops+redFee hm c eu a fee := by
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  have same := RoundedMidpointLeaf.Visits.square_differential Q c u (Pooling.innerEuler G tag c eu)
    (doubledCeiling G c) (pooled_price hm c sat a half) fee
  refine ⟨Subtype.ext ?_,same.2⟩
  exact congrArg (liftRows tag) (congrArg Subtype.val same.1)

private theorem blue_fee (hn : 0<n) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (b : Fin m) (half : Tight (blueMass G c) b) (fee : SquareFee n) :
    (unitBlue hn c u eu sat b half fee).value=(unitBlue hn c u eu sat b half).value ∧
    (unitBlue hn c u eu sat b half fee).ops=(unitBlue hn c u eu sat b half).ops+
      redFee (G:=(swapParts G).network) hn c ((swapParts G).innerEuler c eu) b fee := by
  unfold unitBlue
  dsimp only
  generalize_proofs eu' sat'
  obtain ⟨value,ops⟩ := red_fee (G:=(swapParts G).network) hn c u ((swapParts G).innerEuler c eu) sat' b half fee
  exact ⟨congrArg _ value,ops⟩

private theorem center_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (fee : AnySquareFee) :
    (unitCenterMeasured hn hm c u eu sat owns (@fee)).value=(unitCenterMeasured hn hm c u eu sat owns).value ∧
    (unitCenterMeasured hn hm c u eu sat owns (@fee)).ops=(unitCenterMeasured hn hm c u eu sat owns).ops+
      centerFee hn hm c eu owns (@fee) := by
  let pick (φ : AnySquareFee) : Work (SmallPartCapacity.Output G c 1) :=
    match chooseOwner c owns with
    | .inl a => unitRed hm c u eu sat a.val a.property φ
    | .inr b => unitBlue hn c u eu sat b.val b.property φ
  let zero : AnySquareFee := fun {_} _ _ => 0
  have delta : (pick (@fee)).value=(pick (@zero)).value ∧
      (pick (@fee)).ops=(pick (@zero)).ops+centerFee hn hm c eu owns (@fee) := by
    unfold pick centerFee
    cases chooseOwner c owns with
    | inl a => exact red_fee hm c u eu sat a.val a.property fee
    | inr b => exact blue_fee hn c u eu sat b.val b.property fee
  let report (y : SmallPartCapacity.Output G c 1) := saturatedReport c y.val y.property.1 sat
  exact ⟨congrArg report delta.1,delta.2⟩

def compactFee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c)
    (owns : HasOwner G c) (fee : AnySquareFee) : ℕ := by
  let Q := graph G c
  let T := (ActiveTerminals.prepare Q 1 1).value
  let one := fun _ : Fin Q.nE => 1
  have fit := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans fit.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans fit.2
  exact centerFee (G:=T.graph) red blue one (T.euler one (UnitCopyRead.innerEuler G c eu))
    (T.hasOwner one red blue (owner (G:=G) c owns)) (@fee)

private theorem compact_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (fee : AnySquareFee) :
    (compactCenter hn hm c u eu sat owns (@fee)).value=(compactCenter hn hm c u eu sat owns).value ∧
    (compactCenter hn hm c u eu sat owns (@fee)).ops=(compactCenter hn hm c u eu sat owns).ops+
      compactFee hn hm c eu owns (@fee) := by
  let Q := graph G c
  let T := (ActiveTerminals.prepare Q 1 1).value
  let one := fun _ : Fin Q.nE => 1
  have fit := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans fit.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans fit.2
  obtain ⟨value,ops⟩ := center_fee (G:=T.graph) red blue one (fun _ => le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns)) (@fee)
  let leaf (φ : AnySquareFee) := unitCenterMeasured (G:=T.graph) red blue one (fun _ => le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns)) (@φ)
  let zero : AnySquareFee := fun {_} _ _ => 0
  let restore (s : Checked T.graph one) := UnitEdgeReport.measured G c u (T.checked one s)
  let rest (s : Checked T.graph one) := 8*s.val.rows.length+2
  let table := (ActiveTerminals.prepare Q 1 1).ops
  change (restore (leaf (@fee)).value).value=(restore (leaf (@zero)).value).value ∧
    table+(leaf (@fee)).ops+rest (leaf (@fee)).value+(restore (leaf (@fee)).value).ops=
      table+(leaf (@zero)).ops+rest (leaf (@zero)).value+(restore (leaf (@zero)).value).ops+
        compactFee hn hm c eu owns (@fee)
  change (leaf (@fee)).value=(leaf (@zero)).value at value
  change (leaf (@fee)).ops=(leaf (@zero)).ops+compactFee hn hm c eu owns (@fee) at ops
  rw [value,ops]
  exact ⟨rfl,by ac_rfl⟩

theorem centerOn_fee (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE→ℕ)
    (h : H=G) {c : Fin G.nE→ℕ} (hc : HEq d c) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (fee : AnySquareFee) :
    (centerOn hn hm H d h hc u eu sat owns (@fee)).value=(centerOn hn hm H d h hc u eu sat owns).value ∧
    (centerOn hn hm H d h hc u eu sat owns (@fee)).ops=(centerOn hn hm H d h hc u eu sat owns).ops+
      compactFee hn hm c eu owns (@fee) := by
  cases h
  cases hc
  exact compact_fee hn hm _ u eu sat owns (@fee)

end Multiflow.DoubleClique.Island.RoundedFrozenPhysical
