import Multiflow.Results.Fractionality.DoubleCliqueSpectrum
import Multiflow.Results.FixedDemands.DoubleCliqueTriangle

/-! The prescribed double triangle follows by taking the (3,3) entry
of the metric spectrum. -/
namespace Multiflow.DoubleClique.Triangle

theorem problem51_of_exact_spectrum (h : ExactSpectrum 3 3 (denominators 3 3)) :
    DoubleTriangleExistence :=
  problem51_of_spectrum h.1.1.2

theorem fixed_exact_of_exact_spectrum (lower : FixedTriangleLower)
    (h : ExactSpectrum 3 3 (denominators 3 3)) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 :=
  fixed_exact_of_spectrum lower h.2.1.2

/-- Apply the full metric classification at (3,3) on the private-stem network. -/
theorem doubleTriangle_of_full_spectrum
    (spectrum : ∀ n m : ℕ, 0 < n → 0 < m → ExactSpectrum n m (denominators n m))
    (lower : FixedTriangleLower) :
    DoubleTriangleExistence ∧ IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 := by
  have entry := spectrum 3 3 (by decide) (by decide)
  exact ⟨problem51_of_exact_spectrum entry, fixed_exact_of_exact_spectrum lower entry⟩

end Multiflow.DoubleClique.Triangle
