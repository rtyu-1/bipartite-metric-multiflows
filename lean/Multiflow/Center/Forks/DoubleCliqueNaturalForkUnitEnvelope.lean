import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitPattern

/-! Root distances and opposite-root incidences of three unit links. -/
namespace Multiflow.DoubleClique.Island.NaturalFork

namespace UnitPattern

def radius (w : UnitPattern) (h : Fin 2) : ℕ :=
  match w with
  | .rootFirst => if h = 0 then 0 else 2
  | .centerFirst => if h = 0 then 2 else 0
  | .midpoints _ _ => 1

def mid : UnitPattern → ℕ
  | .midpoints _ _ => 1
  | _ => 0

def hit (w : UnitPattern) (h : Fin 2) (b : Fin 8) : ℕ :=
  match w with
  | .midpoints x y => if (if h = 0 then x else y) = b then 1 else 0
  | _ => 0

end UnitPattern

def unitRadius (w : Fin 3 → UnitPattern) (i : Fin 4) : ℕ :=
  ∑ k, (w k).radius (pairSide k i)

def unitHits (w : Fin 3 → UnitPattern) (i : Fin 4) (b : Fin 8) : ℕ :=
  ∑ k, (w k).hit (pairSide k i) b

def unitMidCount (w : Fin 3 → UnitPattern) : ℕ := ∑ k, (w k).mid

def unitToll (P Q i j : Fin 4) : ℕ :=
  (if P = i ∨ P = j then 2 else 0) + (if Q = i ∨ Q = j then 2 else 0)

/-- The port tolls cover differences of root distances and incidences
with any two distinct opposite roots. -/
def UnitEnvelope (w : Fin 3 → UnitPattern) (P Q : Fin 4) : Prop :=
  ∀ i j : Fin 4, i ≠ j →
    unitRadius w i ≤ unitRadius w j + unitToll P Q i j ∧
    ∀ b d : Fin 8, b ≠ d →
      2 * (unitHits w i b + unitHits w j d) ≤ 2 * unitMidCount w + unitToll P Q i j

end Multiflow.DoubleClique.Island.NaturalFork
