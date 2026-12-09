import Multiflow.Results.Counterexamples.VanetikCounterexample
import Multiflow.Results.Counterexamples.VanetikCuts

/-! Vanetik's strict augmentation inequality (published Claim 3.2,
preprint Claim 4.2) on the seven-edge two-clique network. -/
namespace Multiflow.DoubleClique.Vanetik

variable {n m : ℕ}

/-- Half the difference between the sum of the individual isolating cuts
and the cut isolating the whole terminal set. -/
noncomputable def beta (G : Network n m) (c : Fin G.nE → ℕ)
    (X : Finset (Terminal n m)) : ℝ :=
  ((∑ t ∈ X, (lambda G c {t} : ℝ)) - (lambda G c X : ℝ)) / 2

theorem beta_one : beta graph capacity {a1,b1} = 1 := by
  obtain ⟨a, b, pair⟩ := three_cuts
  have ne : a1 ≠ b1 := by decide
  simp [beta, ne, a, b, pair]

/-- An optimal flow cannot realize a positive increase in reward.
The competing flow may have arbitrary nonnegative real path weights. -/
theorem no_gain_of_optimal {G : Network n m} {c : Fin G.nE → ℕ}
    {F : Stock G} (optimal : Optimal G c F) {gain : ℝ} (positive : 0 < gain) :
    ¬ ∃ H : Stock G, Feasible G c H ∧ reward F + gain ≤ reward H := by
  rintro ⟨H, feasible, improves⟩
  have upper := optimal.2 H feasible
  unfold reward at improves
  linarith

/-- The integral witness has a positive beta deficit. No feasible flow,
on any grid, attains the increase required by the augmentation claim. -/
theorem counterexample :
    let X : Finset (Terminal 3 3) := {a1,b1}
    SimpleClutter 3 3 ∧ SameColourPacking.MaximalStable (↑X : Set (Terminal 3 3)) ∧
    InnerEuler graph capacity ∧
    OnGrid 1 flow ∧ Optimal graph capacity flow ∧
    reward flow = (5:ℝ)/2 ∧ endpointAmount flow X = 0 ∧ beta graph capacity X = 1 ∧
    endpointAmount flow X < beta graph capacity X ∧
    ¬ ∃ H : Stock graph, Feasible graph capacity H ∧
      reward flow + (beta graph capacity X - endpointAmount flow X)/2 ≤ reward H := by
  dsimp only
  refine ⟨simple_clutter (by decide) (by decide), pair_maximal, inner_euler,
    flow_integral, flow_optimal, flow_reward,
    flow_pair, beta_one, ?_, no_gain_of_optimal flow_optimal ?_⟩ <;>
    rw [flow_pair, beta_one] <;> norm_num

end Multiflow.DoubleClique.Vanetik
