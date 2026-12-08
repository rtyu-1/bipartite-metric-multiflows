import Multiflow.Results.Fractionality.DoubleCliqueExact
import Multiflow.Results.FixedDemands.DoubleTriangleLower

/-! The least denominators for the six prescribed demands. Upper
bounds specialize the full weighted metric spectrum at (3,3); the lower
bound uses the four-tree instance with integer quotas. -/
namespace Multiflow.DoubleClique

theorem fixed_triangle_exact :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  fixed_triangle_exact_of_lower fixedTriangleLower

theorem fixed_triangle_euler_dvd {k : ℕ} (bound : FixedTriangleEulerBound k) : 2∣k := by
  have lower := fixedTriangle_denominator_dvd (fixedTriangle_double_of_joint bound)
  omega

end Multiflow.DoubleClique
