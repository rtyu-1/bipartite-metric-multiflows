import Multiflow.Center.NeighborLabels.DoubleCliqueAABActiveReceiver
import Multiflow.Center.NeighborLabels.DoubleCliqueAABSpectrum

/-! The center case of the weighted double-clique table is closed.
Only finite pinned duality remains in this entry point. -/
namespace Karzanov.DoubleClique
open Island

theorem spectrum_of_pinned_duality
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_duality_and_noAAB dual (fun k hk B => B.noAAB hk hk (dual k hk)) n m hn hm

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

end Karzanov.DoubleClique
