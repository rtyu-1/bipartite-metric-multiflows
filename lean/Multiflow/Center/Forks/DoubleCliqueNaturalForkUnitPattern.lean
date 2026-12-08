import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCertificate

/-! The two possible shapes of an ordered unit link at the first left root. -/
namespace Multiflow.DoubleClique.Island.NaturalFork

inductive UnitPattern where
  | rootFirst
  | centerFirst
  | midpoints (a b : Fin 8)
deriving DecidableEq

namespace UnitPattern

def site (w : UnitPattern) (h : Fin 2) : Site 3 8 :=
  match w with
  | .rootFirst => if h = 0 then .left 0 else .center
  | .centerFirst => if h = 0 then .center else .left 0
  | .midpoints a b => .midpoint 0 (if h = 0 then a else b)

def valid : UnitPattern → Prop
  | .midpoints a b => a ≠ b
  | _ => True

end UnitPattern
end Multiflow.DoubleClique.Island.NaturalFork
