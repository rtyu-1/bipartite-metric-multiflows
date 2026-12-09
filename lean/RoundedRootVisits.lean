import RoundedBitSolver
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRootVisits

/-! Exact multiplicities of large-arity solver invocations from the public
rounded original-network entries. An observer changes only the work field
of the classified large solver, including inside the actual padding adapter. -/
namespace Multiflow.DoubleClique.RoundedRootVisits
open GeneratorRootBits ClassifiedOriginal Island
variable {n m : ℕ} {G : Network n m}

private def backend : PositiveArity.Large := fun {_ _} ha hb =>
  RoundedMixed.solve (fun a b => AlgorithmFinal.classified a b) ha hb

def metered (hn : 0<n) (hm : 0<m) (fee : RootCall→ℕ) : UnitMethod n m :=
  PositiveArity.unit hn hm (observe (@backend) fee)

theorem euler (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) (fee : RootCall→ℕ) :
    let plain := RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even
    let watch := RoundedSolveWork.euler hn hm (metered hn hm fee) c even
    let calls := finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)
    plain.answer=RoundedBitSolver.euler hn hm G c even ∧ watch.answer=plain.answer ∧
      watch.unitOps=plain.unitOps+(calls.map fee).sum := by
  refine ⟨RoundedSolveWork.euler_value ..,?_,euler_meter hn hm c even (@backend) fee⟩
  rw [RoundedSolveWork.euler_value,RoundedSolveWork.euler_value]
  exact Subtype.ext (GeneratorRootBits.finish_value hn hm c even _ (@backend) fee)

theorem general (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (fee : RootCall→ℕ) :
    let plain := RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c
    let watch := RoundedSolveWork.general hn hm (metered hn hm fee) c
    let calls := generalCalls hn hm G c
    plain.answer=RoundedBitSolver.general hn hm G c ∧ watch.answer=plain.answer ∧
      watch.unitOps=plain.unitOps+(calls.map fee).sum := by
  refine ⟨RoundedSolveWork.general_value ..,?_,general_meter hn hm c (@backend) fee⟩
  rw [RoundedSolveWork.general_value,RoundedSolveWork.general_value]
  exact Subtype.ext (GeneratorRootBits.finish_value hn hm _ _ _ (@backend) fee)

private theorem selected_count (keep : RootCall→Bool) (xs : List RootCall) :
    (xs.map (fun x => if keep x then 1 else 0)).sum=(xs.filter keep).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h,ih,Nat.add_comm]

/-- Each matching generator occurrence is counted, even when several
pieces submit the same graph. Choosing every root yields the total count. -/
theorem filtered_count (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (keep : RootCall→Bool) :
    let unit := RoundedBitSolver.unit hn hm
    let count := metered hn hm (fun x => if keep x then 1 else 0)
    (RoundedSolveWork.general hn hm count c).unitOps=(RoundedSolveWork.general hn hm unit c).unitOps+
      ((generalCalls hn hm G c).filter keep).length ∧ ∀ even : InnerEuler G c,
    (RoundedSolveWork.euler hn hm count c even).unitOps=(RoundedSolveWork.euler hn hm unit c even).unitOps+
      ((finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)).filter keep).length := by
  exact ⟨(general hn hm c _).2.2.trans (congrArg (_+·) (selected_count keep _)),
    fun even => (euler hn hm c even _).2.2.trans (congrArg (_+·) (selected_count keep _))⟩

/-- The public backend's ordered list, reconstructed from each generator's
measured unit-work increment, agrees at every position with the generator trace. -/
theorem ordered (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    measuredGeneralCalls hn hm (@backend) c=generalCalls hn hm G c ∧ ∀ even : InnerEuler G c,
      measuredFinishCalls hn hm (@backend) c even (RoundedOriginalSolver.certificate hn hm c)=
        finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c) :=
  ⟨general_list ..,fun _ => finish_list ..⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``euler,``general,``filtered_count,``ordered] do
    unless (←collectAxioms decl).all allowed.contains do throwError "Unexpected axioms in {decl}"

end Multiflow.DoubleClique.RoundedRootVisits
