import Multiflow.Center.AdjacentVertices.SectionSevenSplit
import Multiflow.Algorithm.Recursion.DoubleCliqueWeightedSpectrumSolver
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend

/-! Section 7 supplies a value-preserving split on every bridgeless center
component. After the split scan misses, the solver finds an ordinary bridge
that an optimal flow leaves unused.

The constructors below return flows on the original network. -/

namespace Multiflow.DoubleClique.AlgorithmFinal
open Island GeneratorAssembly AlgorithmCorrect
variable {n m : ℕ}

theorem noResidual (hn : 3 ≤ n) (hm : 3 ≤ m) (B : PositiveCenterResidual n m) : False :=
  B.impossible_of_nonempty_parts (by omega) (by omega)

/-- A bridgeless center remaining after every physical fork test has failed
is unreachable in the normalized algorithm. -/
theorem classified (hn : 3 ≤ n) (hm : 3 ≤ m) : Classified n m :=
  noResidual hn hm

/-- Physical routes on the sharp Eulerian grid for the two input arities. -/
noncomputable def solveEuler (hn : 0 < n) (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (G : Network n m) (c : Fin G.nE → ℕ) (euler : InnerEuler G c) :
    SmallPartCapacity.Output G c (denominators n m).1 :=
  WeightedSpectrumSolver.euler hn hm lp ok (fun a b => classified a b) G c euler

/-- Physical routes on the sharp unrestricted grid for the two input arities. -/
noncomputable def solveGeneral (hn : 0 < n) (hm : 0 < m) (lp : LP) (ok : Checked lp)
    (G : Network n m) (c : Fin G.nE → ℕ) :
    SmallPartCapacity.Output G c (denominators n m).2 :=
  WeightedSpectrumSolver.general hn hm lp ok (fun a b => classified a b) G c

/-- Sharp Eulerian output from the original graph and capacities, using the
verified rational primal/dual backend at every recursive query. -/
noncomputable def solveEulerChecked (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (euler : InnerEuler G c) :
    SmallPartCapacity.Output G c (denominators n m).1 :=
  solveEuler hn hm OriginalBackend.solve OriginalBackend.solve_checked G c euler

/-- Sharp unrestricted output with the recursive LP queries instantiated. -/
noncomputable def solveGeneralChecked (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    SmallPartCapacity.Output G c (denominators n m).2 :=
  solveGeneral hn hm OriginalBackend.solve OriginalBackend.solve_checked G c

/-- The center branch of the stock dispatcher returns an actual ordinary
bridge. An optimum on the original graph leaves the selected edge unused. -/
theorem center_bridge_complete {G : Network n m} (hn : 3≤n) (hm : 3≤m)
    (c : Fin G.nE → ℕ) (normal : UnitFour G c) (one : ∀ e, c e=1)
    (loopless : PhysicalForks.Loopless G c) (nd : NoSleeves.NoDirect c)
    (conn : NoSleeves.Connected c) (W : PositiveEdgeStep.ValueOracle n m)
    (exactW : ∀ H, EdgePriceQuery.ExactValue H (W H))
    (center : WeightedComponent.run (by omega) (by omega) c normal loopless W = .center) :
    ∃ e, BridgeSearch.scan G = some e ∧ OrdinaryBridge G e ∧
      ∃ F : Stock G, Optimal G c F ∧ SaturatedPairing G c F ∧ load F e=0 := by
  have h₁ : 2≤n := by omega
  have h₂ : 2≤m := by omega
  cases found : BridgeSearch.scan G with
  | none =>
    exact (noResidual hn hm (WeightedComponent.centerResidual h₁ h₂ c normal one loopless
      nd conn W exactW center found)).elim
  | some e =>
    have ord := (PositiveSweep.mem_ordinaryEdges e).mp (List.mem_of_find?_eq_some found)
    have bridge := (BridgeSearch.separates_iff G e ord).mp (List.find?_some found)
    have valid := WeightedComponent.run_correct h₁ h₂ c normal one loopless nd conn W exactW
    rw [center] at valid
    exact ⟨e,rfl,bridge,WeightedComponent.center_bridge h₁ h₂ c normal one loopless nd valid e found⟩

#print axioms center_bridge_complete
#print axioms noResidual
#print axioms classified
#print axioms solveEuler
#print axioms solveGeneral
#print axioms solveEulerChecked
#print axioms solveGeneralChecked
end Multiflow.DoubleClique.AlgorithmFinal
