import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalSpectrum
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueSquareBound

/-! Paper-facing entry points with the integral line and square cases
supplied by the physical arc decompositions. The fixed-demand conclusion
continues to use the original six private-stem quotas. -/
namespace Multiflow.DoubleClique
open Island

/-- For a specified pair of side sizes only its two relevant smaller
problems enter the priced-branch elimination; the square is proved. -/
theorem Island.PricedFailure.impossible_of_small_bounds {n m : ℕ} (B : PricedFailure n m)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (squareDual : ∀ H : Network 2 2, PinnedDuality H)
    (red : 3 ≤ m → EulerBound 2 m 1) (blue : 3 ≤ n → EulerBound 2 n 1) : False := by
  have side {r : ℕ} (hr : 2 ≤ r) (larger : 3 ≤ r → EulerBound 2 r 1) : EulerBound 2 r 1 := by
    rcases (show r=2 ∨ 3≤r by omega) with rfl|h
    · exact LineFlow.eulerBound_two_two
    · exact larger h
  exact B.impossible hn hm dual squareDual (side hm red) (side hn blue) LineFlow.eulerBound_two_two

/-- The small-size row is complete once the classical integral theorem
has been supplied for sizes (2,r), r at least three. -/
theorem spectrum_of_remaining_upper_bounds
    (two : ∀ r, 3 ≤ r → EulerBound 2 r 1)
    (large : ∀ n m, 3 ≤ n → 3 ≤ m → EulerBound n m 2)
    {n m : ℕ} (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_upper_bounds (LineFlow.two_euler_of_three_le two) LineFlow.generalBound_one_two large hn hm

theorem spectrum_of_remaining_core_rounding
    (two : ∀ r, 3 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ H : Network n m, PinnedDuality H)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (round : ∀ n m, 3 ≤ n → 3 ≤ m → CentralCoreRounding n m)
    {n m : ℕ} (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_central_core (LineFlow.two_euler_of_three_le two) dual single round hn hm

theorem spectrum_of_remaining_center_classification
    (two : ∀ r, 3 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ H : Network n m, PinnedDuality H)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (classify : ∀ n m, 3 ≤ n → 3 ≤ m → CenterClassification n m)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_center_classification (LineFlow.two_euler_of_three_le two) dual single classify n m hn hm

/-- Specializing the full paper theorem at (3,3) gives the original
Eulerian conjecture and the sharp general fixed-demand denominator. -/
theorem triangle_of_remaining_center_classification
    (two : ∀ r, 3 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ H : Network n m, PinnedDuality H)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (classify : ∀ n m, 3 ≤ n → 3 ≤ m → CenterClassification n m)
    (lower : FixedTriangleLower) :
    DoubleTriangleExistence ∧ IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_remaining_center_classification two dual single classify) lower

/-- The fixed-demand result at six terminals can instead use only the
single small case (2,3) and the structural inputs for (3,3). -/
theorem triangle_of_three_three_classification (small : EulerBound 2 3 1)
    (dual : ∀ H : Network 3 3, PinnedDuality H) (squareDual : ∀ H : Network 2 2, PinnedDuality H)
    (single : DistinctNaturalForkInput 3 3) (classify : CenterClassification 3 3) (lower : FixedTriangleLower) :
    DoubleTriangleExistence ∧ IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 := by
  have half : EulerBound 3 3 2 := by
    by_contra no
    obtain ⟨B,_⟩ := (half_failure_iff_armed_center (by decide : 3≤3) (by decide : 3≤3)
      dual squareDual single small small LineFlow.eulerBound_two_two).mp no
    exact UniqueCenterFailure.no_layout B (dual B.G) small small (classify B)
  exact ⟨Triangle.problem51_of_spectrum half,Triangle.fixed_exact_of_spectrum lower (quarter_of_euler_half half)⟩

end Multiflow.DoubleClique
