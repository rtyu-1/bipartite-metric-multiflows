import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBounds

/-! The reverse directional join of two seeds supplies a second upper
bound. For two midpoint tails its equality cases prescribe the two pins
in the second witness. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
variable {n m : ℕ}

/-- First uncross X and Y to bound the reverse join, then uncross X
and this reverse join. Both comparisons use the same exterior function. -/
def reverseTest (s : Terminal n m) (X Y : Triple n m) : Prop :=
  let J := pair join Y X
  let h := 2 * (-3 + secondFee s Y)
  let budget := h - 2 * low s (pair meet X Y) - low s (pair join X Y)
  low s J ≤ budget ∧
    2 * low s (pair meet X J) + low s (pair join X J) + low s (pair join J X) ≤
      2 * (-3 + budget)

open Lean Elab Tactic Meta

local elab "shared_mid_cases" : tactic => withMainContext do
  let mut coords : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    let type ← whnf d.type
    if type.isAppOfArity ``Fin 1 then coords := coords.push (d.fvarId,type)
  let names := (Array.range coords.size).map fun i => mkIdent (Name.mkSimple ("pinCoord" ++ toString i))
  let mut goal ← getMainGoal
  for i in [:coords.size] do goal ← goal.rename coords[i]!.1 names[i]!.getId
  replaceMainGoal [goal]
  for j in [:coords.size] do
    for i in [:j] do
      if ← isDefEq coords[i]!.2 coords[j]!.2 then
        let l := names[i]!
        let r := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $l = $r <;> try subst $r)))
  let sep := mkIdent `sep
  let fits := mkIdent `fits
  let trial := mkIdent `trial
  let near := mkIdent `near
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [*,eq_comm] at $sep:ident)
    | (solve | simp [siteDist,leftPrice,rightPrice, *,eq_comm] at $near:ident)
    | (solve | simp [*,eq_comm])
    | (solve | simp [secondFee,low,test,misturn,owned,central,natural,siteDist,leftPrice,rightPrice,
        max_def, *, eq_comm] at $fits:ident)
    | (solve | simp [reverseTest,secondFee,pair,meet,join,low,test,misturn,owned,central,natural,
        siteDist,leftPrice,rightPrice,max_def, *, eq_comm] at $trial:ident)))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem midpoint_left (s c : Fin n) (b d : Fin m) (p q : Site n m) (sep : s ≠ c)
    (near : siteDist (.left s) q ≤ 1)
    (fits : low (.inl s) (p,q,p) ≤ secondFee (.inl s) (p,q,p))
    (trial : reverseTest (.inl s) (.midpoint s b,.midpoint c d,.midpoint c d) (p,q,p)) :
    b ≠ d ∧ p = .midpoint c b ∧ (q = .left s ∨ q = .midpoint s d) := by
  cases p <;> cases q <;> shared_mid_cases

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem midpoint_right (s c : Fin m) (b d : Fin n) (p q : Site n m) (sep : s ≠ c)
    (near : siteDist (.right s) q ≤ 1)
    (fits : low (.inr s) (p,q,p) ≤ secondFee (.inr s) (p,q,p))
    (trial : reverseTest (.inr s) (.midpoint b s,.midpoint d c,.midpoint d c) (p,q,p)) :
    b ≠ d ∧ p = .midpoint b c ∧ (q = .right s ∨ q = .midpoint d s) := by
  cases p <;> cases q <;> shared_mid_cases

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
