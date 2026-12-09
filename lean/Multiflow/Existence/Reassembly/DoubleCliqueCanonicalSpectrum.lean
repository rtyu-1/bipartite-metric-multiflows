import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalRounding
import Multiflow.Results.Fractionality.DoubleCliqueSpectrumEndgame
import Multiflow.Results.Fractionality.DoubleCliqueCorollaries

/-! The structural classification is the missing implication. Once it
supplies a physical layout on a minimum obstruction, the proof of
the spectrum and its private-stem double-triangle corollary is closed. -/
namespace Multiflow.DoubleClique
open Island

def HasCanonicalLayout {n m : ℕ} (G : Network n m) : Prop :=
  ∃ a b e : ℕ, Nonempty (CanonicalCuts.Layout G (Fin a) (Fin b) (Fin e))

theorem UniqueCenterFailure.no_layout {n m : ℕ} (B : Island.UniqueCenterFailure n m)
    (dual : PinnedDuality B.G) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    ¬ HasCanonicalLayout B.G := by
  rintro ⟨a,b,e,⟨L⟩⟩
  have full := L.gridOpt dual red blue
  exact B.bad ((funext B.one).symm ▸ full)

def CenterClassification (n m : ℕ) : Prop :=
  ∀ B : Island.UniqueCenterFailure n m, HasCanonicalLayout B.G

theorem spectrum_of_center_classification
    (two : ∀ r, 1 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ G : Network n m, PinnedDuality G)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (classify : ∀ n m, 3 ≤ n → 3 ≤ m → CenterClassification n m)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) := by
  classical
  apply spectrum_of_upper_bounds two LineFlow.generalBound_one_two _ hn hm
  intro p q hp hq
  have red := two q (by omega)
  have blue := two p (by omega)
  by_contra bad
  obtain ⟨B,_⟩ := (half_failure_iff_armed_center hp hq (dual p q) (dual 2 2)
    (single p q hp hq) red blue (two 2 (by decide))).mp bad
  exact UniqueCenterFailure.no_layout B (dual _ _ _) red blue (classify p q hp hq B)

/-- This entry goes through the proved implication from the full metric
spectrum to fixed demands on the private-stem network. -/
theorem triangle_of_center_classification
    (two : ∀ r, 1 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ G : Network n m, PinnedDuality G)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (classify : ∀ n m, 3 ≤ n → 3 ≤ m → CenterClassification n m)
    (fixedLower : FixedTriangleLower) :
    DoubleTriangleExistence ∧ IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 :=
  Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_center_classification two dual single classify) fixedLower

end Multiflow.DoubleClique
