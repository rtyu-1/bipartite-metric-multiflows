import Multiflow.Model.Duality.DoubleCliquePotentials

/-! Uncrossing two site potentials on a physical edge for arbitrary part sizes.
All distances are the doubled distances of the site graph. -/
namespace Multiflow.DoubleClique.Island.SitePrice
variable {n m : ℕ}

/-- Meet in the order rooted at the center. -/
def meet : Site n m → Site n m → Site n m
  | .center, _ | _, .center => .center
  | .left a, .left b => if a = b then .left a else .center
  | .right a, .right b => if a = b then .right a else .center
  | .left a, .right b | .right b, .left a => .midpoint a b
  | .left a, .midpoint i j | .midpoint i j, .left a => if a = i then .midpoint i j else .center
  | .right b, .midpoint i j | .midpoint i j, .right b => if b = j then .midpoint i j else .center
  | .midpoint a b, .midpoint i j => if a = i ∧ b = j then .midpoint a b else .center

/-- Directional join, with the first argument fixing the direction. -/
def join : Site n m → Site n m → Site n m
  | .center, q => q
  | .left a, _ => .left a
  | .right b, _ => .right b
  | .midpoint a b, .center => .midpoint a b
  | .midpoint a b, .left i => if a = i then .left i else .right b
  | .midpoint a b, .right j => if b = j then .right j else .left a
  | .midpoint a b, .midpoint i j =>
      if a = i then (if b = j then .midpoint a b else .left a)
      else if b = j then .right b else .midpoint a b

@[simp] theorem meet_self (p : Site n m) : meet p p = p := by cases p <;> simp [meet]
@[simp] theorem join_self (p : Site n m) : join p p = p := by cases p <;> simp [join]

-- Split only equalities between coordinates in the same part. On an equal
-- branch substitution removes that coordinate from later comparisons.
-- On a distinct branch simp retains the resulting disequality.
open Lean Elab Tactic Meta
local elab "separate_coordinates" : tactic => withMainContext do
  let mut types : Array Expr := #[]
  let mut vars : Array FVarId := #[]
  for decl in ← getLCtx do
    if decl.type.isAppOfArity ``Fin 1 then
      types := types.push decl.type
      vars := vars.push decl.fvarId
  let names := (Array.range types.size).map fun i => mkIdent (Name.mkSimple ("siteCoord" ++ toString i))
  let mut renamed ← getMainGoal
  for i in [:vars.size] do renamed ← renamed.rename vars[i]! names[i]!.getId
  replaceMainGoal [renamed]
  for j in [:types.size] do
    for i in [:j] do
      if ← isDefEq types[i]! types[j]! then
        let l := names[i]!
        let r := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $l = $r <;> try subst $r)))
  evalTactic (← `(tactic| all_goals simp_all [meet,join,siteDist,leftPrice,rightPrice,eq_comm]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Uncrossing on one physical edge. The proof distinguishes the four
site constructors and the equality partitions of their coordinates. -/
theorem edge_inequality (p q r t : Site n m) :
    2 * siteDist (meet p r) (meet q t) + siteDist (join p r) (join q t) +
      siteDist (join r p) (join t q) ≤ 2 * (siteDist p q + siteDist r t) := by
  cases p <;> cases q <;> cases r <;> cases t <;>
    separate_coordinates
end Multiflow.DoubleClique.Island.SitePrice
