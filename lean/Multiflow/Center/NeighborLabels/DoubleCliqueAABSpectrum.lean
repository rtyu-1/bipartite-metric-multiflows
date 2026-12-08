import Multiflow.Center.Configuration.DoubleCliqueNoAABAtlas
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalPortAssembly
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalSpectrum
import Multiflow.Model.Duality.DoubleCliquePinnedUnitReduction

/-! The remaining center obstruction is an individual single-arm star
with two active ports. Physical layout assembly and the exclusion of
double-arm vertices require no separate hypotheses. -/
namespace Karzanov.DoubleClique
open Island
open private two_sides_from_duality from Multiflow.Results.Fractionality.DoubleCliqueStructuralSpectrum

theorem Island.UniqueCenterFailure.layout_of_noAAB {n m : ℕ} (B : UniqueCenterFailure n m)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (no : NoAAB B) : HasCanonicalLayout B.G := by
  obtain ⟨A⟩ := B.goodStarAtlas_of_noAAB hn hm dual no
  exact A.hasCanonicalLayout hn hm dual

/-- Each minimum center obstruction contains an actual two-active star. -/
theorem Island.UniqueCenterFailure.has_aab {n m : ℕ} (B : UniqueCenterFailure n m)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G) : ¬NoAAB B := by
  obtain ⟨red,blue⟩ := two_sides_from_duality (by omega : 2≤n) (by omega : 2≤m) dual
  exact fun no => Karzanov.DoubleClique.UniqueCenterFailure.no_layout B (dual _) red blue (B.layout_of_noAAB hn hm dual no)

/-- The full table from diagonal finite pinned duality and the local
AAB exclusion. -/
theorem spectrum_of_duality_and_noAAB
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (noAAB : ∀ k, 3≤k → ∀ B : UniqueCenterFailure k k, NoAAB B)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_duality_and_assembly dual (fun k hk B _ =>
    B.layout_of_noAAB hk hk (dual k hk) (noAAB k hk B)) n m hn hm

theorem triangle_of_duality_and_noAAB
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (noAAB : ∀ k, 3≤k → ∀ B : UniqueCenterFailure k k, NoAAB B)
    (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 := by
  obtain ⟨half,quarter⟩ := Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_duality_and_noAAB dual noAAB) lower
  exact ⟨fixedTriangle_joint_exact lower half,quarter⟩

/-- Equal primal and pinned costs on finite all-unit networks with even
degrees at every vertex, including the terminals. -/
def UnitEvenPinCertificates (n m : ℕ) : Prop :=
  ∀ (G : Network n m), (∀ v, Even (degree G (fun _ => 1) v)) →
    ∃ (F : Stock G) (p : Pinned G), Feasible G (fun _ => 1) F ∧
      value F=pinnedCost (fun _ => 1) p

/-- The two outstanding inputs can both be stated on unit-capacity
graphs and are only required at equal part sizes at least three. -/
theorem spectrum_of_unit_certificates_and_noAAB
    (pins : ∀ k, 3≤k → UnitEvenPinCertificates k k)
    (exclude : ∀ k, 3≤k → ∀ B : UniqueCenterFailure k k, NoAAB B)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_duality_and_noAAB (fun k hk => pinnedDuality_of_unit_even (pins k hk)) exclude n m hn hm

theorem triangle_of_unit_certificates_and_noAAB
    (pins : ∀ k, 3≤k → UnitEvenPinCertificates k k)
    (exclude : ∀ k, 3≤k → ∀ B : UniqueCenterFailure k k, NoAAB B)
    (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  triangle_of_duality_and_noAAB (fun k hk => pinnedDuality_of_unit_even (pins k hk)) exclude lower

end Karzanov.DoubleClique
