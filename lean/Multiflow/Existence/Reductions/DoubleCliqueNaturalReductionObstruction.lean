import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
import Multiflow.Existence.Splitting.DoubleCliquePositiveObstruction
import Multiflow.Existence.InternalEdges.DoubleCliqueForcedShares

/-! Recognition of a positive, core-labeled obstruction on the original
free metric, starting from failure of the Eulerian grid theorem. -/
namespace Multiflow.DoubleClique.Island

/-- The part of Hirai's Proposition 3.6 used by this reduction. Every
live edge has unit capacity. Ordinary vertices have degree four and
the chosen ordinary vertex has four different neighbors. Its label in
the indicated optimal potential is a natural terminal label (the set
Sρ in the paper). The conclusion uses the two-degree-two-vertex graph
at ατ = 2 and the real objective, as defined by `SingleSplittableFork`.
Hirai assumes both terminal parts have at least three elements.
The assumptions are left visible at the final theorem's interface. -/
def DistinctNaturalForkInput (n m : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c → (∀ e, c e = 1) →
    ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) →
      (∀ e, 0 < c e → G.edge e ≠ (v,v)) → ¬ ParallelAt G c v →
      (∃ t, f.val v = natural t) → SingleSplittableFork G c v

/-- Applies also to a prescribed minimum obstruction after removing direct
terminal edges and disconnected components. -/
theorem NormalizedObstruction.core_forced_of_one {n m k : ℕ} (B : NormalizedObstruction n m k)
    (one : ∀ e, B.c e = 1) (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 0 < k)
    (dual : ∀ H : Network n m, PinnedDuality H) (single : DistinctNaturalForkInput n m)
    :
      (∀ f ∈ minimizers B.G B.c, ∀ v, (∀ t, v ≠ B.G.terminal t) → CoreSite (f.val v)) ∧
      (∃ F : Stock B.G, Optimal B.G B.c F) ∧
      ∀ F : Stock B.G, Optimal B.G B.c F → ∀ e, IsOrdinaryEdge B.G e → 0 < cutLength B.c e →
        tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
        tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2 := by
  let t : Terminal n m := .inl ⟨0,by omega⟩
  have core := B.core_of_distinct_natural_forks hk t dual (single B.G B.c B.normal one)
  obtain ⟨_,_,F,opt,_,_⟩ := all_minimizers_price B.c (dual B.G)
  refine ⟨core,⟨F,opt⟩,?_⟩
  intro R best e ordinary price
  have euler : InnerEuler B.G B.c := by
    intro v away
    rw [B.normal.2 v away]
    exact ⟨2,rfl⟩
  exact sleeve_half_of_minimal_counterexample (by omega) (by omega) dual B.c euler e (one e)
    ordinary price (fun f hf => ⟨core f hf _ ordinary.1,core f hf _ ordinary.2⟩) hk
    (fun red blue b _ => B.smallerMass _ _ (unitFour_corner B.c e (one e) red blue b B.normal))
    B.bad R best

/-- A genuine all-unit obstruction with core labels and both color
loads equal to one half in every optimal stock on each priced sleeve. -/
theorem positive_core_forced_of_failure {n m k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (hk : 0 < k)
    (dual : ∀ H : Network n m, PinnedDuality H) (single : DistinctNaturalForkInput n m)
    (fail : ¬ EulerBound n m k) :
    ∃ B : NormalizedObstruction n m k, (∀ e, B.c e = 1) ∧
      (∀ f ∈ minimizers B.G B.c, ∀ v, (∀ t, v ≠ B.G.terminal t) → CoreSite (f.val v)) ∧
      (∃ F : Stock B.G, Optimal B.G B.c F) ∧
      ∀ F : Stock B.G, Optimal B.G B.c F → ∀ e, IsOrdinaryEdge B.G e → 0 < cutLength B.c e →
        tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
        tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2 := by
  obtain ⟨B,one⟩ := positive_obstruction_of_failure fail
  exact ⟨B,one,B.core_forced_of_one one hn hm hk dual single⟩

end Multiflow.DoubleClique.Island
