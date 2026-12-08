import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTailTests

/-! Lower bounds from uncrossing an exterior row with two sharp natural
barriers. The kept ports are the first two entries of the triple. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
variable {n m : ℕ}

/-- A natural barrier `R` is unchanged by its forward join. If the
reverse join returns `U`, its exact price cancels from the inequality. -/
def cornerStep (lower : Triple n m → ℤ) (R U : Triple n m) : ℤ :=
  let M := pair meet U R
  let J := pair join U R
  let x := 2 * (lower M + 1)
  let raw := if U = J then x else (x + lower J + 1) / 2
  roundUp ((midIndicator U.1 : ℤ) + midIndicator U.2.1 + midIndicator U.2.2) raw

def cornerBound (s c : Terminal n m) : ℕ → Triple n m → ℤ
  | 0 => strongLow s
  | k+1 => fun U =>
      let old := cornerBound s c k
      max (old U) (max (cornerStep old (natural s,natural c,natural c) U)
        (cornerStep old (natural c,natural s,natural c) U))

/-- Two kept half-capacity edges supply the deficit against the true root
once the two same-side barriers have been used for three rounds. -/
def TwoCornerCheck (s c : Terminal n m) (U : Triple n m) : Prop :=
  0 ≤ 2 * cornerBound s c 3 U + (siteDist (natural s) U.1 : ℤ) + (siteDist (natural s) U.2.1 : ℤ)

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
