import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPoint

/-! A chamber of the product of the two unit stars for the same-colour
objective. Both coordinates may reach one at the same supply vertex. -/
namespace Multiflow.DoubleClique.HiraiStar

structure Point (n m : ℕ) where
  i : Fin n
  j : Fin m
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  x_le : x ≤ 1
  y_le : y ≤ 1

noncomputable def Point.gap {n m : ℕ} (p q : Point n m) : ℝ :=
  max (Threshold.branchDist p.i q.i p.x q.x) (Threshold.branchDist p.j q.j p.y q.y)

end Multiflow.DoubleClique.HiraiStar
