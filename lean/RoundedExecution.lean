import RoundedBitWork
import RoundedCertifiedOutput
import RoundedWholePricing
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedExecutionBounds

/-! The graph-size work estimate, original-capacity register estimates and
the path/edge-length certificates refer to the same rounded public solver. -/
namespace Multiflow.DoubleClique.RoundedExecution
open GeneratorAssembly InputPolynomial Island
variable {n m : ℕ} {G : Network n m}

private abbrev centers : MixedSharp.Classification := fun a b => AlgorithmFinal.classified a b

def Returned {k : ℕ} (c : Fin G.nE → ℕ) (answer : RoundedCertifiedOutput.Solution G c k)
    (run : RoundedSolveWork.Receipt G c k) : Prop :=
  run.answer.val = answer.rows ∧
    run.recorded ≤ RoundedSolveWork.totalBudget G RoundedMixed.unitCoefficient 6 ∧
    answer.rows.length ≤ 5*G.nE^2 ∧
    (∀ r∈answer.rows, ∃ e, r.1.uses e ∧ r.2.size≤(c e).size+2 ∧
      ((r.2:ℚ)/k).num.natAbs.size≤(c e).size+2 ∧ ((r.2:ℚ)/k).den.size≤3) ∧
    (∀ part, part.Sublist answer.rows → ∀ e,
      let load := RawPaths.loadUnits part e
      load.size≤(c e).size+2 ∧ ((load:ℚ)/k).num.natAbs.size≤(c e).size+2 ∧ ((load:ℚ)/k).den.size≤3) ∧
    (Optimal G c (interpret k answer.rows) ∧ OnGrid k (interpret k answer.rows)) ∧
    Admissible G (fun e => (answer.twiceLength[e] : ℝ)/2) ∧
    value (interpret k answer.rows) = dualCost G c (fun e => (answer.twiceLength[e] : ℝ)/2)

theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      RoundedExecutionBounds.Input hn hm G c (@centers) (C*(input G c)^k) ∧
      RoundedWholePricing.AtInput hn hm G c (C*(input G c)^k) ∧
      Returned c (RoundedCertifiedOutput.general hn hm c)
        (RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c) ∧
      ∀ even : InnerEuler G c, Returned c (RoundedCertifiedOutput.euler hn hm c even)
        (RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even) := by
  obtain ⟨A,i,bounds⟩ := RoundedExecutionBounds.original
  obtain ⟨B,j,visits⟩ := RoundedWholePricing.both
  refine ⟨A+B,max i j,?_⟩
  intro n m hn hm G c
  let S := input G c
  have pos : 0<S := by dsimp [S,input]; omega
  have wa : A*S^i≤(A+B)*S^(max i j) := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right pos (le_max_left ..))
  have wb : B*S^j≤(A+B)*S^(max i j) := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right pos (le_max_right ..))
  refine ⟨(bounds hn hm G c (@centers)).mono wa,(visits hn hm G c).mono wb,?_,?_⟩
  · let solution := RoundedCertifiedOutput.general hn hm c
    obtain ⟨agree,paid⟩ := RoundedBitWork.general_total hn hm c
    exact ⟨(congrArg Subtype.val agree).trans (RoundedCertifiedOutput.general_rows hn hm c).symm,paid,
      solution.short,fun _ h => PathBitSize.row_bits (by decide) (by decide) solution.optimal.1 h,
      fun _ sub e => PathBitSize.partial_load_bits (by decide) (by decide) solution.optimal.1 sub e,
      ⟨solution.optimal,solution.grid⟩,solution.admissible,solution.tight⟩
  · intro even
    let solution := RoundedCertifiedOutput.euler hn hm c even
    obtain ⟨agree,paid⟩ := RoundedBitWork.euler_total hn hm c even
    exact ⟨(congrArg Subtype.val agree).trans (RoundedCertifiedOutput.euler_rows hn hm c even).symm,paid,
      solution.short,fun _ h => PathBitSize.row_bits (by decide) (by decide) solution.optimal.1 h,
      fun _ sub e => PathBitSize.partial_load_bits (by decide) (by decide) solution.optimal.1 sub e,
      ⟨solution.optimal,solution.grid⟩,solution.admissible,solution.tight⟩

open Lean Elab Command in
run_cmd do
  let ax ← collectAxioms ``both
  unless ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "Unexpected axioms in RoundedExecution.both: {ax}"

end Multiflow.DoubleClique.RoundedExecution
