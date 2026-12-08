import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityFrame

/-! Coordinates for the lattice of edge capacities even at ordinary vertices.
The chart depends only on the incidence matrix of the physical graph. -/
namespace Multiflow.DoubleClique.CapacityRays

variable {n m : ℕ}

structure ParityChart (G : Network n m) where
  E : Matrix (Fin G.nE) (Fin G.nE) ℤ
  encode : (Fin G.nE → ℤ) → (Fin G.nE → ℤ)
  restore : ∀ x, (∀ v, (∀ t, v ≠ G.terminal t) →
    (2:ℤ) ∣ ∑ e, incidence G v e * x e) → E.mulVec (encode x) = x
  nonsingular : E.det ≠ 0
  even : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ j,
    (2:ℤ) ∣ ∑ e, incidence G v e * E e j

end Multiflow.DoubleClique.CapacityRays
