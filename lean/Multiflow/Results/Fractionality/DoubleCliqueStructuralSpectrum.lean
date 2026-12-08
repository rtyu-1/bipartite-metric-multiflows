import Multiflow.Model.Duality.DoubleCliquePinnedPadding
import Multiflow.Existence.Reassembly.DoubleCliqueTwoSideIntegral
import Multiflow.Algorithm.PathRecovery.DoubleCliqueReducedSpectrum

/-! Pointwise use of pinned duality in the remaining structural proof.
Each large instance supplies both smaller integrality bounds and square
duality by restriction. For the full table it suffices to classify the
large instances with equal part sizes. -/
namespace Multiflow.DoubleClique
open Island

/-- The entire middle row, including stars with one terminal in one part,
needs duality only for the two-pole problem of the indicated size. -/
theorem middle_exact_of_pinned_duality {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (size : 3 < n + m) (small : min n m ≤ 2)
    (dual : ∀ G : Network 2 (max n m), PinnedDuality G) : ExactSpectrum n m (1,2) := by
  have two := TwoSide.eulerBound_of_pinned_duality dual
  have eu : EulerBound n m 1 := by
    by_cases h : n ≤ 2
    · exact euler_mono h (le_max_right n m) two
    · exact eulerBound_swap (euler_mono (by omega) (le_max_left n m) two)
  have excluded := middle_nonintegral
    (fun h => (by decide : ¬ (2 : ℕ) ∣ 1) (SmallStar.general_lower h))
    (fun h => (by decide : ¬ (2 : ℕ) ∣ 1) (SmallBridge.general_lower h)) hn hm size
  refine ⟨⟨⟨by decide,eu⟩,fun _ hk => hk.1⟩,
    ⟨⟨by decide,generalBound_of_eulerBound eu⟩,?_⟩⟩
  intro k hk
  have ne : k ≠ 1 := fun eq => excluded (eq ▸ hk.2)
  change 2 ≤ k
  have positive := hk.1
  omega

private theorem two_sides_from_duality {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ G : Network n m, PinnedDuality G) : EulerBound 2 m 1 ∧ EulerBound 2 n 1 := by
  have swapped : ∀ G : Network m n, PinnedDuality G := fun G => pinnedDuality_swap G (dual _)
  exact ⟨TwoSide.eulerBound_of_pinned_duality
      (pinnedDuality_mono (by decide) (by omega) hn le_rfl dual),
    TwoSide.eulerBound_of_pinned_duality
      (pinnedDuality_mono (by decide) (by omega) hm le_rfl swapped)⟩

theorem euler_iff_central_core_of_duality {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ G : Network n m, PinnedDuality G) (single : DistinctNaturalForkInput n m) :
    EulerBound n m 2 ↔ CentralCoreRounding n m := by
  obtain ⟨red,blue⟩ := two_sides_from_duality (by omega : 2 ≤ n) (by omega : 2 ≤ m) dual
  exact euler_iff_central_core hn hm dual
    (pinnedDuality_mono (by decide) (by decide) (by omega) (by omega) dual)
    single red blue LineFlow.eulerBound_two_two

/-- A classification on the given pair of part sizes gives both exact
denominators there. All subsidiary duality and integrality statements
are consequences of the given finite pinned duality. -/
theorem large_exact_of_local_classification {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ G : Network n m, PinnedDuality G) (single : DistinctNaturalForkInput n m)
    (classify : CenterClassification n m) : ExactSpectrum n m (2,4) := by
  obtain ⟨red,blue⟩ := two_sides_from_duality (by omega : 2 ≤ n) (by omega : 2 ≤ m) dual
  apply large_exact_of_half hn hm
  by_contra failure
  obtain ⟨B,_⟩ := (half_failure_iff_armed_center hn hm dual
    (pinnedDuality_mono (by decide) (by decide) (by omega) (by omega) dual)
    single red blue LineFlow.eulerBound_two_two).mp failure
  exact UniqueCenterFailure.no_layout B (dual _) red blue (classify B)

/-- It suffices to establish the three large-case inputs on the diagonal.
An unequal pair embeds in the square with the larger of its two part sizes. -/
theorem spectrum_of_diagonal_classification
    (dual : ∀ k, 3 ≤ k → ∀ G : Network k k, PinnedDuality G)
    (single : ∀ k, 3 ≤ k → DistinctNaturalForkInput k k)
    (classify : ∀ k, 3 ≤ k → CenterClassification k k)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) := by
  apply spectrum_of_remaining_upper_bounds _ _ hn hm
  · intro r hr
    exact TwoSide.eulerBound_of_pinned_duality
      (pinnedDuality_mono (by decide) (by omega) (by omega) le_rfl (dual r hr))
  · intro a b ha hb
    let k := max a b
    have hk : 3 ≤ k := ha.trans (le_max_left a b)
    have exactDiagonal := large_exact_of_local_classification hk hk
      (dual k hk) (single k hk) (classify k hk)
    exact euler_mono (le_max_left a b) (le_max_right a b) exactDiagonal.1.1.2

/-- Both least denominators for the prescribed six-terminal problem
follow from the full metric spectrum and the prescribed-demand lower bound. -/
theorem triangle_of_diagonal_classification
    (dual : ∀ k, 3 ≤ k → ∀ G : Network k k, PinnedDuality G)
    (single : ∀ k, 3 ≤ k → DistinctNaturalForkInput k k)
    (classify : ∀ k, 3 ≤ k → CenterClassification k k) (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 := by
  obtain ⟨half,quarter⟩ := Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_diagonal_classification dual single classify) lower
  exact ⟨fixedTriangle_joint_exact lower half,quarter⟩

end Multiflow.DoubleClique
