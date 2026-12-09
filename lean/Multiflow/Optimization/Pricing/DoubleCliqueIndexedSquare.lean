import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointRoadGrid
import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledSquareRead
import Multiflow.Algorithm.UnitReduction.DoubleCliqueDirectPeel

/-! Materialize edge endpoints before a two-pole solve. Pooled terminal
identification and parallel-copy decoding are evaluated once per slot. -/
namespace Multiflow.DoubleClique.Island.IndexedSquare
open AlgorithmArithmeticSparse OptimizedPricing ForkGridPhase
variable {r : ℕ} [NeZero r]

private def snapshot (Q : Network 2 r) : Network 2 r :=
  let slots := Vector.ofFn Q.edge
  {Q with edge := fun j => slots[j.val]}

omit [NeZero r] in
private theorem snapshot_eq (Q : Network 2 r) : snapshot Q=Q := by
  have eq : (fun j : Fin Q.nE => (Vector.ofFn Q.edge)[j.val])=Q.edge := by funext j;exact Vector.getElem_ofFn j.isLt
  cases Q
  simp_all [snapshot]

/-- A terminal-only bank reads its base from physical edge rewards. The
caller meters this scan with endpoint and copy-table initialization. -/
private def baseReport (Q : Network 2 r) : Work ℕ :=
  let one := fun _ : Fin Q.nE => 1
  let a := (DirectPeel.prepare Q one 1).value
  if ∀i,a.capacity i=0 then ⟨2*a.gain,0⟩
  else BoundedQuery.scalarReport (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) one

private theorem base_exact (Q : Network 2 r) : (baseReport Q).value=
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
  · rfl

private theorem base_ops (Q : Network 2 r) : (baseReport Q).ops≤
    (BoundedQuery.scalarReport (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) (fun _ => 1)).ops := by
  unfold baseReport
  dsimp only
  split <;> first | exact Nat.zero_le _ | rfl

private def unitAt (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) : Work (Answer Q (fun _ => 1) 1) :=
  let one := fun _ : Fin Q.nE => 1
  let p := baseReport Q
  let rows := MidpointRoadGrid.square Q one (fun _ => le_rfl) eu p.value (base_exact Q).symm
  ⟨rows.value,p.ops+rows.ops⟩

private def onEq (P Q : Network 2 r) (same : P=Q) (eu : InnerEuler Q (fun _ => 1)) :
    Work (Answer Q (fun _ => 1) 1) :=
  let small := unitAt P (same.symm ▸ eu)
  ⟨same ▸ small.value,small.ops⟩

def solve (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) : Work (Answer Q (fun _ => 1) 1) :=
  onEq (snapshot Q) Q (snapshot_eq Q) eu

theorem solve_eq (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) :
    solve Q eu=unitAt Q eu := by
  have same {P : Network 2 r} (eq : P=Q) : onEq P Q eq eu=unitAt Q eu := by cases eq;rfl
  exact same (snapshot_eq Q)

theorem units (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) : ∀ z∈(solve Q eu).value.val,z.2=1 := by
  rw [solve_eq]
  change ∀ z ∈ (MidpointRoadGrid.square Q (fun _ => 1) (fun _ => le_rfl) eu _ (base_exact Q).symm).value.val,z.2=1
  rw [MidpointRoadGrid.square_value]
  exact MidpointGridLeaf.square_units Q _ (fun _ => le_rfl) eu _ (base_exact Q).symm

open private square_bound from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule

theorem ops_bound (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1))
    (eight : Frozen.LocalReports.DegreeEight Q (fun _ => 1)) (s : ℕ) (room : 1+9*Q.nV+264*Q.nE≤s) :
    (solve Q eu).ops≤(3+3*s)*(PersistentCost.query s*ForkPhaseSchedule.multiplier s) := by
  let u := fun _ : Fin Q.nE=>1
  let hr := Nat.pos_of_ne_zero (NeZero.ne r)
  let base := baseReport Q
  have first := scalar_le (by decide) hr Q u (fun _ => le_rfl) (by omega : 1+Q.nV+Q.nE≤s) (le_refl s)
  have tail := square_bound Q u (fun _ => le_rfl) eu eight base.value (base_exact Q).symm s room
  rw [solve_eq]
  change base.ops+(MidpointRoadGrid.square Q u _ eu base.value _).ops≤_
  have extra := MidpointRoadGrid.square_work Q u (fun _ => le_rfl) eu eight base.value (base_exact Q).symm s (by omega)
  have allRoads := extra.trans (Nat.add_le_add tail (MidpointRoadGrid.reserve_le s))
  have total := Nat.add_le_add ((base_ops Q).trans first) allRoads
  refine total.trans_eq ?_
  unfold ForkTagPhases.rate
  ring

end Multiflow.DoubleClique.Island.IndexedSquare
