import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBounds

namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SitePrice
variable {n m : ℕ}

open Lean Elab Tactic Meta
local elab "joint_partition" : tactic => withMainContext do
  let mut types : Array Expr := #[]
  let mut vars : Array FVarId := #[]
  for d in ← getLCtx do
    let t ← whnf d.type
    if t.isAppOfArity ``Fin 1 then
      types := types.push t
      vars := vars.push d.fvarId
  let names := (Array.range types.size).map fun i => mkIdent (Name.mkSimple ("coord" ++ toString i))
  let mut goal ← getMainGoal
  for i in [:vars.size] do goal ← goal.rename vars[i]! names[i]!.getId
  replaceMainGoal [goal]
  for j in [:types.size] do
    for i in [:j] do
      if ← isDefEq types[i]! types[j]! then
        let l := names[i]!
        let r := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $l = $r <;> try subst $r)))
  let sep := mkIdent `sep
  let fits := mkIdent `fits
  let cross := mkIdent `cross
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [dist, *, eq_comm] at $sep:ident)
    | (solve | simp [low,test,secondFee,misturn,owned,SingleArm.central,natural,siteDist,leftPrice,rightPrice,max_def, *, eq_comm] at $fits:ident)
    | (solve | simp [consistent,known,pair,meet,join,low,test,secondFee,misturn,owned,SingleArm.central,natural,siteDist,leftPrice,rightPrice,max_def, *, eq_comm] at $cross:ident)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem repeat_case (s c : Terminal n m) (p q : Site n m) (sep : dist s c=2)
    (fits : low s (p,q,p) ≤ secondFee s (p,q,p))
    (cross : consistent s (.center,natural c,natural c) (p,q,p)) : False := by
  cases s <;> cases c <;> first
    | (solve | simp [dist] at sep)
    | (cases p <;> cases q <;> joint_partition)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem root_case (s c : Terminal n m) (p r : Site n m) (sep : dist s c=2)
    (fits : low s (p,natural s,r) ≤ secondFee s (p,natural s,r))
    (cross : consistent s (.center,natural c,natural c) (p,natural s,r)) : False := by
  cases s <;> cases c <;> first
    | (solve | simp [dist] at sep)
    | (cases p <;> cases r <;> joint_partition)

/-- The second witness either has a zero remote chord or its own port
equals the true root. These two cases exhaust physical sharp witnesses. -/
theorem incompatible_branches (s c : Terminal n m) (p q r : Site n m) (sep : dist s c=2)
    (forms : p=r ∨ q=natural s) (fits : low s (p,q,r) ≤ secondFee s (p,q,r))
    (cross : consistent s (.center,natural c,natural c) (p,q,r)) : False := by
  rcases forms with rfl|rfl
  · exact repeat_case s c _ _ sep fits cross
  · exact root_case s c _ _ sep fits cross

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
