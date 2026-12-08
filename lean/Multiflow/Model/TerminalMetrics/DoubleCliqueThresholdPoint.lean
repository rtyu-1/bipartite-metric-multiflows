import Multiflow.Model.Duality.DoubleCliquePotentials

/-! Common-threshold rounding for the triangle in the product of two unit stars. -/
namespace Multiflow.DoubleClique.Threshold

open Island

/-- A point on a pair of branches in the unit stars. Branch names at height zero
may be chosen arbitrarily. -/
structure Point (n m : ℕ) where
  i : Fin n
  j : Fin m
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hxy : x + y ≤ 1

variable {n m : ℕ}

/-- Path distance between two points of the same star. -/
noncomputable def branchDist {k : ℕ} (i i' : Fin k) (x x' : ℝ) : ℝ :=
  if i = i' then |x - x'| else x + x'

/-- The maximum of the two star distances. -/
noncomputable def Point.gap (p q : Point n m) : ℝ :=
  max (branchDist p.i q.i p.x q.x) (branchDist p.j q.j p.y q.y)

/-- A common threshold chooses a terminal, an incident midpoint or the center. -/
noncomputable def Point.round (p : Point n m) (θ : ℝ) : Site n m :=
  if θ ≤ p.x - p.y then .left p.i
  else if θ ≤ p.y - p.x then .right p.j
  else if θ ≤ p.x + p.y then .midpoint p.i p.j
  else .center

end Multiflow.DoubleClique.Threshold
