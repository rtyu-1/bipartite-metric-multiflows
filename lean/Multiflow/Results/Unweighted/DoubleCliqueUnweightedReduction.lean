import Multiflow.Results.Unweighted.DoubleCliqueUnweightedUnitExpansion
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedCutBudgets

/-! A normalized edge allocation criterion for the complete unweighted spectrum. -/
namespace Multiflow.DoubleClique.SameColourPacking

/-- On a normalized graph a positive edge supplies two units to the two
colours together. Unused units may remain. Each colour has even total
capacity away from its own terminals. The final comparison uses physical
edge prices and the single-terminal minimum cuts in the two colours. -/
def UnitFourBudgets (p q : ℕ) : Prop :=
  ∀ (G : Network p q) (c : Fin G.nE → ℕ), Island.UnitFour G c →
    ∃ (red blue : Fin G.nE → ℕ) (l : Fin G.nE → ℝ),
      (∀ e, red e + blue e ≤ 2*c e) ∧
      InnerEuler (Clique.red G).network red ∧ InnerEuler (Clique.blue G).network blue ∧
      HiraiPaths.PriceFeasible HiraiPaths.commodity G l ∧
      4 * (∑ e, l e * (c e : ℝ)) ≤ colourCutSum G red blue

/-- To establish the unweighted classification it is necessary and sufficient
to construct integer colour capacities just on unit four-valent graphs. -/
theorem spectrum_iff_unitFourBudgets {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (∀ k : ℕ, 0 < k → (Euler p q k ↔ 2 ∣ k) ∧ (General p q k ↔ 4 ∣ k)) ↔
      UnitFourBudgets p q := by
  rw [← half_iff_spectrum hp hq]
  constructor
  · intro half G c unit
    apply (half_iff_priced_cut_budgets (by omega) (by omega) c).1
    apply half G c
    intro v away
    rw [unit.2 v away]
    exact ⟨2, rfl⟩
  · intro alloc G c parity
    obtain ⟨H, d, unit, project⟩ := normalize G c parity
    exact project 2 ((half_iff_priced_cut_budgets (by omega) (by omega) d).2 (alloc H d unit))

end Multiflow.DoubleClique.SameColourPacking
