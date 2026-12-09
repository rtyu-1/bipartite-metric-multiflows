import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridSewing

/-! The component criterion in the frozen case, with all local layouts supplied
by the component construction and primal-dual equality supplied by min-max. -/
namespace Multiflow.DoubleClique.Island.Frozen
open CutParity CutParity.Restriction CutParity.Recovery LocalStocks

variable {n m : ℕ}

/-- Choose a physical local graph for each component. The first red terminal
supplies a default label on slots outside the component. -/
noncomputable def componentLayout (hn : 0<n) (B : Instance n m) (U : Component B.G B.c) :
    BalancedCut.Block B.balanced U (.inl ⟨0,hn⟩) :=
  Classical.choice (BalancedCut.Block.exists_layout (B:=B.balanced) U (.inl ⟨0,hn⟩))

/-- Lemma 6.4. For every share vector, an original optimum realizes those
shares exactly when each cut component admits a physical packing. Local
packings on any common positive grid give an original optimum on that grid. -/
theorem component_cut_criterion (hn : 0<n) (hm : 0<m) (B : Instance n m)
    (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ) :
    ((∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e) ↔
      ∀ U, ∃ F : Stock (componentLayout hn B U).graph, (componentLayout hn B U).PhysicalPacking x F) ∧
    ∀ k : ℕ, 0<k →
      (∀ U, ∃ F : Stock (componentLayout hn B U).graph,
        (componentLayout hn B U).PhysicalPacking x F ∧ OnGrid k F) →
      ∃ S : Stock B.G, Optimal B.G B.c S ∧ OnGrid k S ∧ ∀ e ∈ B.cut,
        tagColorLoad S e (fun r => terminalBlue r.src) false = x e :=
  cut_shares_and_grid B (pinned_minmax B.G hn hm) (componentLayout hn B) nd x

end Multiflow.DoubleClique.Island.Frozen
