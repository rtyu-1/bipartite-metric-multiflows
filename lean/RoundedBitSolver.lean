import AlgorithmMixedSharp
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver

/-! Optimal paths on the original graph with rounded pricing and rounded
phase I in the opening compact solve.
Each generator piece runs the rounded mixed recursion with a price
on the piece itself. Its center case uses the release's checked classification. -/
namespace Multiflow.DoubleClique.RoundedBitSolver

open Island GeneratorAssembly ClassifiedOriginal
variable {n m : ℕ}

/-- Unit pieces of every positive arity use the rounded initial scalar;
small terminal groups are padded by the checked release construction. -/
def unit (hn : 0 < n) (hm : 0 < m) : UnitMethod n m :=
  PositiveArity.unit hn hm (fun ha hb =>
    RoundedMixed.solve (fun a b => AlgorithmFinal.classified a b) ha hb)

/-- Under the inner Euler condition the returned path weights are half-integral. -/
def euler (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) : GridReweight.Output G c 2 :=
  RoundedOriginalSolver.eulerWith hn hm (unit hn hm) G c even

/-- For unrestricted capacities the returned path weights are quarter-integral. -/
def general (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) : GridReweight.Output G c 4 :=
  RoundedOriginalSolver.generalWith hn hm (unit hn hm) G c

theorem euler_spec (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let paths := interpret 2 (euler hn hm G c even).val
    Optimal G c paths ∧ OnGrid 2 paths := (euler hn hm G c even).property

theorem general_spec (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    let paths := interpret 4 (general hn hm G c).val
    Optimal G c paths ∧ OnGrid 4 paths := (general hn hm G c).property

/-- The returned rows come from the rounded price search on doubled capacities
and the rounded sign-repair calls for its actual sparse coefficient table. -/
theorem general_rows_from_rounded_price (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G := G) c
    let even : InnerEuler G d := by
      dsimp only [d]
      rw [StrongSparseSpectrum.doubledTable_eq]
      exact innerEuler_doubleCapacity c
    let winner := (OptimizedPricing.RoundedGridReply.original hn hm d).1
    let table := (SparseCoefficients.compactMeasured hn winner.val).value
    let repair := RepairComparisonGrid.repairAuxiliary table.cells
    (general hn hm G c).val =
      (RoundedOriginalSolver.finish (unit hn hm) G d even
        (RoundedOriginalSolver.atStoredLabelWith hn hm d winner table rfl repair)).val := rfl

#print axioms euler_spec
#print axioms general_spec
#print axioms general_rows_from_rounded_price

end Multiflow.DoubleClique.RoundedBitSolver
