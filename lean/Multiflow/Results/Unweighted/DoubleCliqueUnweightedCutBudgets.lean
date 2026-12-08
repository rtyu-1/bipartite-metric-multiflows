import Multiflow.Results.Unweighted.DoubleCliqueUnweightedOneColourCuts
import Multiflow.Results.Unweighted.DoubleCliqueHiraiLinearDuality

/-! A certificate in terms of per-colour integer edge capacities and
singleton cuts. Each singleton is isolated from terminals of its own clique. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m : ℕ} {G : Network n m}

noncomputable def colourCutSum (G : Network n m) (red blue : Fin G.nE → ℕ) : ℝ :=
  (∑ t, (singletonCut (Clique.red G).network red t : ℝ)) +
    ∑ t, (singletonCut (Clique.blue G).network blue t : ℝ)

/-- Optimizing the two one-colour problems eliminates the two path-table
existence quantifiers in the capacity-preservation condition. -/
theorem preserves_iff_cut_bound (hn : 0 < n) (hm : 0 < m) (c red blue : Fin G.nE → ℕ) :
    PreservesRealPacking G c red blue ↔
      ∀ H : Packing G, Valid c H → 4 * mass H ≤ colourCutSum G red blue := by
  unfold colourCutSum
  constructor
  · intro keep H hv
    obtain ⟨R, B, rv, bv, weight⟩ := keep H hv
    linarith [two_mass_le_isolatingSum rv, two_mass_le_isolatingSum bv]
  · intro bound H hv
    obtain ⟨R, rv, re, _⟩ := oneColourCutMinMax hn (Clique.red G).network red
    obtain ⟨B, bv, be, _⟩ := oneColourCutMinMax hm (Clique.blue G).network blue
    exact ⟨R, B, rv, bv, by linarith [bound H hv]⟩

/-- A half-grid optimum exists exactly when the integral budgets on the
doubled physical graph have the required parity and their singleton cuts
bound all real packings of the original instance. -/
theorem half_iff_cut_budgets (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) :
    GridMaximum G c 2 ↔
      ∃ red blue : Fin G.nE → ℕ, (∀ e, red e + blue e ≤ 2*c e) ∧
        InnerEuler (Clique.red G).network red ∧ InnerEuler (Clique.blue G).network blue ∧
        ∀ H : Packing G, Valid c H → 4 * mass H ≤ colourCutSum G red blue := by
  rw [half_iff_colour_budgets hn hm]
  exact exists_congr fun red => exists_congr fun blue =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      preserves_iff_cut_bound hn hm c red blue

/-- The certificate consists of two integral edge budgets and a single
feasible physical price vector. Its final inequality compares only
isolating-cut capacities and the cost of these prices. -/
theorem half_iff_priced_cut_budgets (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) :
    GridMaximum G c 2 ↔
      ∃ (red blue : Fin G.nE → ℕ) (l : Fin G.nE → ℝ),
        (∀ e, red e + blue e ≤ 2*c e) ∧
        InnerEuler (Clique.red G).network red ∧ InnerEuler (Clique.blue G).network blue ∧
        HiraiPaths.PriceFeasible HiraiPaths.commodity G l ∧
        4 * (∑ e, l e * (c e : ℝ)) ≤ colourCutSum G red blue := by
  rw [half_iff_cut_budgets hn hm]
  constructor
  · rintro ⟨red,blue,fit,re,be,score⟩
    obtain ⟨F,l,fv,prices,tight,_⟩ := HiraiPaths.unweighted_real_optimum G c
    exact ⟨red,blue,l,fit,re,be,prices,tight ▸ score F fv⟩
  · rintro ⟨red,blue,l,fit,re,be,prices,paid⟩
    refine ⟨red,blue,fit,re,be,fun H hv => ?_⟩
    exact (mul_le_mul_of_nonneg_left (HiraiPaths.unweighted_price_bound H hv prices)
      (by norm_num : (0:ℝ) ≤ 4)).trans paid

end Multiflow.DoubleClique.SameColourPacking
