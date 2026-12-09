import Multiflow.Model.Networks.Network
import Mathlib.Data.Real.Basic

/-! The fractional hypothesis and the original joint-Euler existence statement. -/
namespace Multiflow

abbrev RealStock (G : Instance) := Stock G ℝ

namespace RealStock
variable {G : Instance}
abbrev amount (F : RealStock G) (k : Commodity) := Stock.amount F k
abbrev load (F : RealStock G) (e : Fin G.nE) := Stock.load F e
end RealStock

/-- A finite stock of nonnegative real path weights meets every quota exactly. -/
def Instance.FractionallyFeasible (G : Instance) : Prop :=
  ∃ F : RealStock G, (∀ entry ∈ F, 0 ≤ entry.2) ∧
    (∀ k, F.amount k = (G.demand k : ℝ)) ∧ ∀ e, F.load e ≤ (G.capacity e : ℝ)

/-- Joint-Euler half-integrality for the prescribed six, integral, double-triangle quotas. -/
def DoubleTriangleExistence : Prop :=
  ∀ G : Instance, G.JointEuler → G.FractionallyFeasible → G.HalfIntegrallyFeasible

end Multiflow
