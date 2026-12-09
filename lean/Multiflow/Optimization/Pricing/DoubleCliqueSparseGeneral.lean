import Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! Original-capacity entry point using the capacity-independent fractional
backend and the sparse positive-generator reduction. -/
namespace Multiflow.DoubleClique.SparseCapacityReduction
open GeneratorAssembly CapacityReduction
variable {n m k : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

private def initial (a : Island.EdgePriceQuery.Answer G) : Fractional G :=
  ⟨a.pathDen,a.paths,a.dualDen,a.lengths⟩

private theorem check_initial (a : Island.EdgePriceQuery.Answer G) (ok : a.check c = true) :
    (initial G a).check c = true :=
  (Bool.and_eq_true_iff.mp ok).1

/-- The input is the physical graph and its integer capacities. The supplied
normalized solver is invoked only on sparse four-valent child graphs. -/
def general (hk : 0<k) (solve : BoundedReduction.UnitSolver n m k) :
    {rows : Counts G // Optimal G c (interpret (2*k) rows) ∧ OnGrid (2*k) (interpret (2*k) rows)} :=
  let d := doubleCapacity (G:=G) c
  let result := StrongBackendDispatch.certified G d
  solveGeneral c hk (initial G result.value.val) (check_initial G d _ result.value.property) solve

def euler (even : InnerEuler G c) (hk : 0<k) (solve : BoundedReduction.UnitSolver n m k) :
    {rows : Counts G // Optimal G c (interpret k rows) ∧ OnGrid k (interpret k rows)} :=
  let result := StrongBackendDispatch.certified G c
  solveEuler c even hk (initial G result.value.val) (check_initial G c _ result.value.property) solve

theorem general_initial_work :
    let s := 3+G.nV+G.nE
    (StrongBackendDispatch.certified G (doubleCapacity (G:=G) c)).ops ≤
      161000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6+16 :=
  StrongBackendDispatch.solve_work G _

end Multiflow.DoubleClique.SparseCapacityReduction
