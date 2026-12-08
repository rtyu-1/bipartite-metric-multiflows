import Multiflow.Center.Forks.DoubleCliqueNaturalForkSplitting
import Multiflow.Center.Matchings.DoubleCliquePhysicalActiveEdge

/-! The weighted double-clique table and its fixed-demand double-triangle
corollary after natural four-fork splitting. The remaining structural
input concerns the physical layout at the unique center. -/
namespace Karzanov.DoubleClique
open Island

/-- Natural-root splitting follows from the finite pinned duality
assumption. The remaining geometric input constructs the center layout. -/
theorem spectrum_of_duality_and_assembly
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (assemble : ∀ k, 3≤k → NaturalArmAssembly k k)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_natural_arm_assembly dual (fun k hk =>
    NaturalFork.distinctNaturalForkInput_of_duality (dual k hk)) assemble n m hn hm

/-- Specialize the full weighted metric spectrum to the fixed-demand
double triangle. The fixed-demand lower bound is an additional input. -/
theorem triangle_of_duality_and_assembly
    (dual : ∀ k, 3≤k → ∀ G : Network k k, PinnedDuality G)
    (assemble : ∀ k, 3≤k → NaturalArmAssembly k k) (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 := by
  obtain ⟨half,quarter⟩ := Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_duality_and_assembly dual assemble) lower
  exact ⟨fixedTriangle_joint_exact lower half,quarter⟩

end Karzanov.DoubleClique
