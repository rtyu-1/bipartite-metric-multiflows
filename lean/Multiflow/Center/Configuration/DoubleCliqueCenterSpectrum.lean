import Multiflow.Algorithm.PathRecovery.DoubleCliqueReducedSpectrum
import Multiflow.Center.AdjacentVertices.SectionSevenSplit
import Multiflow.Center.Forks.DoubleCliqueNaturalForkSplitting
import Multiflow.Model.Duality.DoubleCliquePinnedUnitReduction
import Multiflow.Results.Fractionality.DoubleCliqueCorollaries

/-! In the last case of the half-integrality induction, Section 7 joins
the two terminal arms at each ordinary vertex to obtain an integral optimum. -/
namespace Multiflow.DoubleClique
open Island

theorem spectrum_of_pinned_duality
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) := by
  have two (r : ℕ) (hr : 3 ≤ r) : EulerBound 2 r 1 :=
    TwoSide.eulerBound_of_pinned_duality
      (pinnedDuality_mono (by decide) (by omega) (by omega) le_rfl (dual r hr))
  apply spectrum_of_remaining_upper_bounds two _ hn hm
  intro a b ha hb
  let k := max a b
  have hk : 3 ≤ k := ha.trans (le_max_left a b)
  apply euler_mono (le_max_left a b) (le_max_right a b)
  change EulerBound k k 2
  by_contra failure
  have square : ∀ G : Network 2 2, PinnedDuality G :=
    pinnedDuality_mono (by decide) (by decide) (by omega) (by omega) (dual k hk)
  obtain ⟨B, _⟩ := (half_failure_iff_armed_center hk hk (dual k hk) square
    (NaturalFork.distinctNaturalForkInput_of_duality (dual k hk))
    (two k hk) (two k hk) LineFlow.eulerBound_two_two).mp failure
  obtain ⟨F, opt, integral, _, _⟩ := B.sectionSeven_paired_optimum hk hk
  exact B.bad (NoSleeves.half_of_integral B.c ⟨F, opt, integral⟩)

/-- Every all-unit network with even degree at every vertex has a feasible
stock and a pinned potential with equal objective values. -/
def UnitEvenPinCertificates (n m : ℕ) : Prop :=
  ∀ (G : Network n m), (∀ v, Even (degree G (fun _ => 1) v)) →
    ∃ (F : Stock G) (p : Pinned G), Feasible G (fun _ => 1) F ∧
      value F = pinnedCost (fun _ => 1) p

/-- It suffices to prove pinned duality on all-unit, all-even networks
with equal part sizes. The remaining spectrum reductions are theorems. -/
theorem spectrum_of_unit_certificates (pins : ∀ k, 3≤k → UnitEvenPinCertificates k k)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_pinned_duality (fun k hk => pinnedDuality_of_unit_even (pins k hk)) n m hn hm

theorem triangle_of_unit_certificates (pins : ∀ k, 3≤k → UnitEvenPinCertificates k k)
    (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 := by
  obtain ⟨half,quarter⟩ := Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_unit_certificates pins) lower
  exact ⟨fixedTriangle_joint_exact lower half,quarter⟩

end Multiflow.DoubleClique
