import AlgorithmFinal
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedSharp
import Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalAsymptotic

/-! Optimal original-edge paths and their arithmetic bounds for every
pair of nonempty terminal parts. The same run returns the path table and
its operation count. The checked center proof covers every recursive shore. -/
namespace Multiflow.DoubleClique.AlgorithmFinal

open Island ClassifiedOriginal Asymptotics
variable {n m : ℕ}

private theorem allCenters : ∀ {a b : ℕ}, 3 ≤ a → 3 ≤ b → AlgorithmCorrect.Classified a b :=
  fun {_ _} hn hm => classified hn hm

private def mixed : PositiveArity.Large :=
  fun {_ _} hn hm => MixedSharp.solve (@allCenters) hn hm

private theorem mixedBound : PositiveArity.Bounded (@mixed) MixedSharp.unitCoefficient 4 :=
  fun {_ _} hn hm G c normal => MixedSharp.solve_work (@allCenters) hn hm G c normal

private theorem mixedPositive : PositiveArity.Positive (@mixed) :=
  fun {_ _} hn hm G c normal => MixedSharp.solve_positive (@allCenters) hn hm G c normal

/-- The coefficient for the uniform half- and quarter-grid construction,
including its isolated-terminal extension at small arities. -/
def strongUnitCoefficient := PositiveArity.coefficient MixedSharp.unitCoefficient 4

/-- The normalized half-grid solver used by the original-input reports.
The returned natural count includes its full recursive work. -/
def unitStrongReport (hn : 0 < n) (hm : 0 < m) : UnitMethod n m :=
  PositiveArity.unit hn hm (@mixed)

theorem unitStrongReport_work (hn : 0 < n) (hm : 0 < m) :
    UnitBound (unitStrongReport hn hm) strongUnitCoefficient 4 :=
  PositiveArity.unit_work hn hm (@mixed) mixedBound mixedPositive

def eulerStrongReport (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) : Report G c 2 :=
  PositiveArity.euler hn hm (@mixed) G c even

def generalStrongReport (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) : Report G c 4 :=
  PositiveArity.general hn hm (@mixed) G c

theorem eulerStrongReport_work (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (eulerStrongReport hn hm G c even).toCharges.ops ≤ totalBudget strongUnitCoefficient 4 G :=
  PositiveArity.euler_work hn hm (@mixed) mixedBound mixedPositive G c even

theorem generalStrongReport_work (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    (generalStrongReport hn hm G c).toCharges.ops ≤ totalBudget strongUnitCoefficient 4 G :=
  PositiveArity.general_work hn hm (@mixed) mixedBound mixedPositive G c

/-- The returned original paths attain the optimum on the quarter grid,
and this execution obeys the input-size budget. -/
theorem generalStrongReport_spec (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    let r := generalStrongReport hn hm G c
    let paths := GeneratorAssembly.interpret 4 r.answer.val
    Optimal G c paths ∧ OnGrid 4 paths ∧ r.toCharges.ops ≤ totalBudget strongUnitCoefficient 4 G :=
  ⟨(generalStrongReport hn hm G c).answer.property.1, (generalStrongReport hn hm G c).answer.property.2,
    generalStrongReport_work hn hm G c⟩

/-- A single constant works as both terminal arities, the graph size, and
all capacities vary. `realRate 11 N` is `N^(9/2) * (2+log₂ N)^11`. -/
theorem generalStrongReport_isBigO {ι : Type*} (f : Filter ι) (n m : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i)
    (G : ∀ i, Network (n i) (m i)) (c : ∀ i, Fin (G i).nE → ℕ) :
    (fun i => ((generalStrongReport (hn i) (hm i) (G i) (c i)).toCharges.ops : ℝ))
      =O[f] (fun i => realRate 11 (3+(G i).nV+(G i).nE)) :=
  generalWith_isBigO f n m hn hm (fun i => PositiveArity.unit (hn i) (hm i) (@mixed))
    strongUnitCoefficient 4 (fun i => PositiveArity.unit_work (hn i) (hm i) (@mixed) mixedBound mixedPositive) G c

end Multiflow.DoubleClique.AlgorithmFinal
