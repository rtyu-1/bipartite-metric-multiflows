import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
import Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare

/-! Read and solve the indexed unit-capacity square input on a rich bridge shore. -/
namespace Multiflow.DoubleClique.Island.RoundedIndexedSquare

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing ForkGridPhase
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
variable {r : ℕ}

open RoundedMidpointLeaf (SquareFee)

section Square
variable [NeZero r]
private def baseReport (Q : Network 2 r) (fee : SquareFee r := fun _ _ => 0) : Work ℕ :=
  let one := fun _ : Fin Q.nE => 1
  let a := (DirectPeel.prepare Q one 1).value
  if ∀i,a.capacity i=0 then ⟨2*a.gain,0⟩
  else let p := RoundedScalar.report (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) one
       ⟨p.value.2,p.ops+fee Q one⟩

private theorem base_exact (Q : Network 2 r) (fee : SquareFee r := fun _ _ => 0) : (baseReport Q fee).value=
    BoundedQuery.value (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) (fun _ => 1) := by
  let u := fun _ : Fin Q.nE=>1
  let a := (DirectPeel.prepare Q u 1).value
  let f := BoundedQuery.labels (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) u
  unfold baseReport
  dsimp only
  split
  · rename_i h
    have zero : pinnedCost a.capacity f=0 := by simp [pinnedCost,dualCost,show ∀i,a.capacity i=0 from h]
    have fee := a.offset f
    rw [zero,zero_add] at fee
    change 2*a.gain=EdgePriceQuery.bill u f
    have same : (EdgePriceQuery.bill u f:ℝ)=2*(a.gain:ℝ) := (EdgePriceQuery.bill_cast u f).trans (congrArg (2*·) fee)
    exact_mod_cast same.symm
  · exact RoundedScalar.scalar_value _ _ _

private def unitAt (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) : Work (Answer Q (fun _ => 1) 1) :=
  let one := fun _ : Fin Q.nE => 1
  let p := baseReport Q fee
  let rows := RoundedMidpointLeaf.square Q one (fun _ => le_rfl) eu p.value (base_exact Q fee).symm fee
  ⟨rows.value,p.ops+rows.ops⟩

private def onEq (P Q : Network 2 r) (same : P=Q) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) :
    Work (Answer Q (fun _ => 1) 1) :=
  let small := unitAt P (same.symm ▸ eu) fee
  ⟨same ▸ small.value,small.ops⟩

private def indexedSquare (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) : Work (Answer Q (fun _ => 1) 1) :=
  onEq (snapshot Q) Q (snapshot_eq Q) eu fee

end Square

end Multiflow.DoubleClique.Island.RoundedIndexedSquare
