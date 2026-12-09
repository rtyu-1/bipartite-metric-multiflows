import AlgorithmMixedSharp
import FixedTriangleDecision
import DoubleStarPhysical
import RoundedPaperAlgorithm
import RoundedFixedTriangleExecution
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedValueGrid
import Multiflow.Results.FixedDemands.DoubleTriangleExactSpectrum
import Multiflow.Algorithm.Certificates.DoubleCliqueExecutableSpectrum
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOutputSize
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking
import Multiflow.Results.Unweighted.DoubleCliqueHiraiSpectrum
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedReduction
import Multiflow.Results.Unweighted.DoubleCliqueSaturatedUnweighted
import Multiflow.Results.Unweighted.DoubleCliqueHiraiSparseCorner
import Multiflow.Results.Unweighted.DoubleCliqueHiraiSplit
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedResidual
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedProjectionExample
import Multiflow.Algorithm.Certificates.DoubleCliqueSharpReturnedRows
import Multiflow.Results.Fractionality.ReleaseCorollaries
import Multiflow.Results.Counterexamples.VanetikFamily
import Lean

/-! Statements of the main results, including the rounded algorithms and
their arithmetic and bit-length bounds. The examples check the statements
used in the paper. The commands below check the named declarations and the
axioms of all project theorems imported by this module. -/

namespace Multiflow.PaperClaims
open DoubleClique DoubleClique.AlgorithmFinal DoubleClique.ClassifiedOriginal Asymptotics

/-- Theorem 3.1 and Table 1. The pair of least positive denominators is
`(1,1)`, `(1,2)` or `(2,4)` according to the sizes of the terminal parts. -/
example (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : ExactSpectrum p q (denominators p q) :=
  exact_spectrum p q hp hq

/-- The sharp nine-edge example with a common capacity on all its edges. -/
example (c k : ℕ) : GridOpt NineEdge.network (fun _ => c) k ↔ 4 ∣ k*c :=
  NineEdge.gridOpt_iff c k

/-- Corollary 3.2. The Euler condition in the first predicate includes the
prescribed demands, as required for the fixed-demand double triangle. -/
example : IsLeast {k : ℕ | 0 < k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 := fixed_triangle_exact

/-- Theorem 3.4, sharp-grid output, including parts of size one or two. -/
example {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (G : Network p q) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) : SmallPartCapacity.Output G c (denominators p q).1 :=
  solveEulerStrong hp hq G c even

example {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (G : Network p q) (c : Fin G.nE → ℕ) :
    SmallPartCapacity.Output G c (denominators p q).2 := solveGeneralStrong hp hq G c

/-- The measured half-grid output under the inner Euler condition. -/
theorem euler_report_spec {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (G : Network p q)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let r := eulerStrongReport hp hq G c even
    let paths := GeneratorAssembly.interpret 2 r.answer.val
    Optimal G c paths ∧ OnGrid 2 paths ∧ r.toCharges.ops ≤ totalBudget strongUnitCoefficient 4 G :=
  ⟨(eulerStrongReport hp hq G c even).answer.property.1,
    (eulerStrongReport hp hq G c even).answer.property.2, eulerStrongReport_work hp hq G c even⟩

/-- The two sharp-grid constructors both return at most five records per
ordered pair of physical edges, including at small terminal arities. -/
example {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (G : Network p q)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (solveEulerStrong hp hq G c even).val.length ≤ 5*G.nE^2 ∧
    (solveGeneralStrong hp hq G c).val.length ≤ 5*G.nE^2 :=
  ⟨solveEulerStrong_length hp hq G c even, solveGeneralStrong_length hp hq G c⟩

/-- Arithmetic cost of the entire six-demand computation, including
the short routing when one is returned. Isolated input vertices do not
enter the bound on indexed graphs. -/
theorem fixed_solve_isBigO {ι : Type*} (f : Filter ι) (G : ι → Instance)
    (mode : ∀ i, FixedTriangleDecision.Mode (G i)) :
    (fun i => ((FixedTriangleDecision.solveWithWork (G i) (mode i)).ops : ℝ))
      =O[f] (fun i => realRate 11 ((G i).nE+1)) := by
  let C := 4256 + 7*totalCoefficient strongUnitCoefficient 4
  let K := 32^4*6*6^11
  apply nineHalves_isBigO f _ _ (C*K*2) 11 (fun _ => by omega)
  intro i
  let m := (G i).nE
  have bill : (FixedTriangleDecision.solveWithWork (G i) (mode i)).ops ≤
      C*FixedTriangleRate.units (3*m+27) := FixedTriangleDecision.solve_cost _ _
  have paid := bill.trans (Nat.mul_le_mul_left C (FixedTriangleRate.units_augmented m))
  have castPaid : ((FixedTriangleDecision.solveWithWork (G i) (mode i)).ops : ℝ) ≤
      (C:ℝ)*(K:ℝ)*(FixedTriangleRate.units (m+1):ℝ) := by
    exact_mod_cast (paid.trans_eq (Nat.mul_assoc C K _).symm)
  have rate : (FixedTriangleRate.units (m+1):ℝ) ≤ 2*realRate 11 (m+1) :=
    FixedTriangleRate.units_real _ (Nat.succ_pos _)
  calc
    _ ≤ _ := castPaid.trans (mul_le_mul_of_nonneg_left rate
      (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg K)))
    _ = _ := by push_cast; ring

/-- The unrestricted measured run returns an optimum on original edges. -/
example {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (G : Network p q) (c : Fin G.nE → ℕ) :
    let r := generalStrongReport hp hq G c
    let paths := GeneratorAssembly.interpret 4 r.answer.val
    Optimal G c paths ∧ OnGrid 4 paths ∧ r.toCharges.ops ≤ totalBudget strongUnitCoefficient 4 G :=
  generalStrongReport_spec hp hq G c

/-- Uniform arithmetic bound for a family in which both arities and all
capacities may vary. `realRate 11 N` is `N^(9/2) * (2 + log₂ N)^11`. -/
example {ι : Type*} (f : Filter ι) (p q : ι → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (G : ∀ i, Network (p i) (q i)) (c : ∀ i, Fin (G i).nE → ℕ) :
    (fun i => ((generalStrongReport (hp i) (hq i) (G i) (c i)).toCharges.ops : ℝ))
      =O[f] (fun i => realRate 11 (3 + (G i).nV + (G i).nE)) :=
  generalStrongReport_isBigO f p q hp hq G c

end Multiflow.PaperClaims

open Lean Elab Command in
run_cmd do
  let roots := #[``Multiflow.DoubleClique.exact_spectrum, ``Multiflow.DoubleClique.grid_spectrum,
    ``Multiflow.DoubleClique.NineEdge.gridOpt_iff, ``Multiflow.DoubleClique.fixed_triangle_exact,
    ``Multiflow.DoubleClique.Island.DoubleStar.adjacent_star_comparison,
    ``Multiflow.DoubleClique.RoundedPaperAlgorithm.both,
    ``Multiflow.DoubleClique.RoundedFixedTriangleExecution.original,
    ``Multiflow.DoubleClique.SameColourPacking.euler_value_halfIntegral,
    ``Multiflow.DoubleClique.SameColourPacking.general_value_quarterIntegral,
    ``Multiflow.DoubleClique.SameColourPacking.general_of_euler,
    ``Multiflow.DoubleClique.SameColourPacking.denominator_obstructions,
    ``Multiflow.DoubleClique.SameColourPacking.stem_grid_of_metric,
    ``Multiflow.DoubleClique.SameColourPacking.half_iff_spectrum,
    ``Multiflow.DoubleClique.SameColourPacking.propertyP,
    ``Multiflow.DoubleClique.HiraiGeometry.terminal_distance,
    ``Multiflow.DoubleClique.HiraiPaths.smoothGrid_of_gridOpt,
    ``Multiflow.DoubleClique.HiraiPaths.unweighted_spectrum_of_hirai,
    ``Multiflow.DoubleClique.SameColourPacking.spectrum_iff_unitFourBudgets,
    ``Multiflow.DoubleClique.HiraiPaths.half_of_terminalCeiling,
    ``Multiflow.DoubleClique.HiraiExtended.indicatorGrid_of_extended_certificate,
    ``Multiflow.DoubleClique.Vanetik.counterexample,
    ``Multiflow.DoubleClique.Vanetik.family_counterexample,
    ``Multiflow.DoubleClique.Vanetik.terminalAtom_eq_singleton,
    ``Multiflow.DoubleClique.Vanetik.clutter_conditions,
    ``Multiflow.DoubleClique.Vanetik.supply_demand_disjoint,
    ``Multiflow.DoubleClique.Vanetik.connected_to_center,
    ``Multiflow.DoubleClique.AlgorithmFinal.solveEulerStrong_length,
    ``Multiflow.DoubleClique.AlgorithmFinal.solveGeneralStrong_length,
    ``Multiflow.DoubleClique.FixedTriangleDecision.solveWithWork,
    ``Multiflow.DoubleClique.FixedTriangleDecision.solve_iff,
    ``Multiflow.DoubleClique.FixedTriangleDecision.solve_cost,
    ``Multiflow.PaperClaims.fixed_solve_isBigO,
    ``Multiflow.DoubleClique.fixed_triangle_bounds, ``Multiflow.DoubleClique.Triangle.fixedCheck_iff,
    ``Multiflow.DoubleClique.Triangle.fixed_feasible_iff_metric_optimum,
    ``Multiflow.DoubleClique.Triangle.fixed_short_of_metric,
    ``Multiflow.AlgorithmArithmetic.Repack.bounded_grid_stock,
    ``Multiflow.DoubleClique.StrongOriginalBackend.solveCertified,
    ``Multiflow.DoubleClique.StrongOriginalBackend.optimal_work,
    ``Multiflow.DoubleClique.StrongOriginalBackend.solveCertified_length,
    ``Multiflow.DoubleClique.StrongBackendDispatch.checked,
    ``Multiflow.DoubleClique.StrongBackendDispatch.solve_work,
    ``Multiflow.DoubleClique.AlgorithmFinal.classified,
    ``Multiflow.DoubleClique.AlgorithmFinal.solveEulerStrong,
    ``Multiflow.DoubleClique.AlgorithmFinal.solveGeneralStrong,
    ``Multiflow.DoubleClique.AlgorithmFinal.unitStrongReport_work,
    ``Multiflow.DoubleClique.AlgorithmFinal.eulerStrongReport,
    ``Multiflow.PaperClaims.euler_report_spec,
    ``Multiflow.DoubleClique.AlgorithmFinal.generalStrongReport,
    ``Multiflow.DoubleClique.AlgorithmFinal.generalStrongReport_spec,
    ``Multiflow.DoubleClique.AlgorithmFinal.generalStrongReport_isBigO]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let dependencies ← collectAxioms name
    unless dependencies.all allowed.contains do
      throwError "Unexpected axioms in {name}: {dependencies}"
    logInfo m!"{name}: {dependencies.qsort Name.lt}"
  logInfo m!"Audited {roots.size} release declarations."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let declarations := env.constants.toList.filterMap fun (name, info) =>
    let user := privateToUserName name
    if (`Multiflow).isPrefixOf user then
      match info with
      | .thmInfo _ => some name
      | .axiomInfo ax => if ax.isUnsafe && user.isInternal then none else some name
      | _ => none
    else none
  if declarations.isEmpty then throwError "No project theorems were imported"
  let (_, state) := ((declarations.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := state.axioms.filter fun ax => !(allowed.contains ax)
  unless unexpected.isEmpty do throwError "Unexpected project axioms: {unexpected}"
  logInfo m!"Audited {declarations.length} imported project theorems and axioms: {state.axioms.qsort Name.lt}"
