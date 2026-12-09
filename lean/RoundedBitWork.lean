import RoundedBitSolver
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedUnitWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSolveWork

/-! The concrete public rounded solver returns the paths in the measured
original-input computation on both grids. The charge below covers the
components listed by `RoundedSolveWork.Receipt.recorded`. -/
namespace Multiflow.DoubleClique.RoundedBitWork

open GeneratorChannels
variable {n m : ℕ} {G : Network n m}

theorem euler (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let r := RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even
    let N := inputSize G
    r.answer = RoundedBitSolver.euler hn hm G c even ∧
    r.recorded ≤ r.unitOps + RoundedSolveWork.coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^10) :=
  ⟨RoundedSolveWork.euler_value ..,RoundedSolveWork.euler_recorded ..⟩

theorem general (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let r := RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c
    let N := inputSize G
    r.answer = RoundedBitSolver.general hn hm G c ∧
    r.recorded ≤ r.unitOps + RoundedSolveWork.coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^10) + G.nE :=
  ⟨RoundedSolveWork.general_value ..,RoundedSolveWork.general_recorded ..⟩

private theorem unit_bound (hn : 0<n) (hm : 0<m) :
    ClassifiedOriginal.UnitBound (RoundedBitSolver.unit hn hm) Island.RoundedMixed.unitCoefficient 6 := by
  unfold RoundedBitSolver.unit
  exact Island.RoundedMixed.unit_work (fun a b => AlgorithmFinal.classified a b) hn hm

/-- The full rounded run on inner-Eulerian capacities, with every recursive unit charge paid. -/
theorem euler_total (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let r := RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even
    r.answer = RoundedBitSolver.euler hn hm G c even ∧
      r.recorded ≤ RoundedSolveWork.totalBudget G Island.RoundedMixed.unitCoefficient 6 :=
  ⟨RoundedSolveWork.euler_value hn hm (RoundedBitSolver.unit hn hm) c even,
    RoundedSolveWork.euler_total hn hm (RoundedBitSolver.unit hn hm) (unit_bound hn hm) c even⟩

/-- The same graph-size bound includes doubling and the recursive calls on doubled capacities. -/
theorem general_total (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let r := RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c
    r.answer = RoundedBitSolver.general hn hm G c ∧
      r.recorded ≤ RoundedSolveWork.totalBudget G Island.RoundedMixed.unitCoefficient 6 :=
  ⟨RoundedSolveWork.general_value hn hm (RoundedBitSolver.unit hn hm) c,
    RoundedSolveWork.general_total hn hm (RoundedBitSolver.unit hn hm) (unit_bound hn hm) c⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``euler, ``general, ``euler_total, ``general_total] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
      throwError "Unexpected axioms in {decl}: {axioms}"

end Multiflow.DoubleClique.RoundedBitWork
