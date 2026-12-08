import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMeetCheck

/-! Local split bounds and the two possible bank orientations of a remote natural label. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
variable {n m : ℕ}

namespace JointCheck
def strengthen (f : ℤ) : ℤ := if f ≤ -4 then f + 2 else f

def strongLow (s : Terminal n m) (X : Triple n m) : ℤ :=
  max (max (low s X) (test s X .center))
    (max (strengthen (fee₀ s X)) (max (strengthen (fee₁ s X)) (strengthen (fee₂ s X))))

def strongPair (s : Terminal n m) (X Y : Triple n m) (x y : ℤ) : Prop :=
  2 * strongLow s (pair meet X Y) + strongLow s (pair join X Y) +
    strongLow s (pair join Y X) ≤ 2 * (x+y)

open Lean Elab Tactic Meta

local elab "natural_tail_cases" : tactic => withMainContext do
  let mut coords : Array (FVarId × Expr) := #[]
  for decl in ← getLCtx do
    let t ← whnf decl.type
    if t.isAppOfArity ``Fin 1 then coords := coords.push (decl.fvarId,t)
  let names := (Array.range coords.size).map fun i => mkIdent (Name.mkSimple ("tailCoord" ++ toString i))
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
  let near := mkIdent `near
  let fits := mkIdent `fits
  let joint := mkIdent `joint
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [*,eq_comm] at $sep:ident)
    | (solve | simp [natural,siteDist,leftPrice,rightPrice, *,eq_comm] at $near:ident)
    | (solve | simp [strongLow,strengthen,fee₀,fee₁,fee₂,low,test,misturn,owned,central,
        natural,siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at $fits:ident)
    | (solve | simp [strongPair,strongLow,strengthen,fee₀,fee₁,fee₂,pair,meet,join,low,test,
        misturn,owned,central,natural,siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at $joint:ident)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem left_tail (s c : Fin n) (b : Fin m) (p q : Site n m) (sep : s≠c)
    (near : siteDist (.left s) q ≤ 1)
    (fits : strongLow (.inl s) (p,q,p) ≤ fee₁ (.inl s) (p,q,p))
    (joint : strongPair (.inl s) (.midpoint s b,.left c,.left c) (p,q,p) (-3) (fee₁ (.inl s) (p,q,p))) :
    False := by cases p <;> cases q <;> natural_tail_cases

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem right_tail (s c : Fin m) (b : Fin n) (p q : Site n m) (sep : s≠c)
    (near : siteDist (.right s) q ≤ 1)
    (fits : strongLow (.inr s) (p,q,p) ≤ fee₁ (.inr s) (p,q,p))
    (joint : strongPair (.inr s) (.midpoint b s,.right c,.right c) (p,q,p) (-3) (fee₁ (.inr s) (p,q,p))) :
    False := by cases p <;> cases q <;> natural_tail_cases

theorem no_natural_tail (s t : Terminal n m) (M p q : Site n m)
    (far : 3 ≤ siteDist (natural s) (natural t)) (adj : siteDist (natural s) M = 1)
    (near : siteDist (natural s) q ≤ 1) (fits : strongLow s (p,q,p) ≤ fee₁ s (p,q,p))
    (joint : strongPair s (M,natural t,natural t) (p,q,p) (-3) (fee₁ s (p,q,p))) : False := by
  cases s <;> cases t <;> first
    | (solve | simp [natural,siteDist,leftPrice,rightPrice] at far)
    | skip
  case inl.inl a c =>
    have sep : a≠c := by intro e; simp [e,natural,siteDist,leftPrice] at far
    cases M <;> simp [natural,siteDist,leftPrice] at adj
    case left i => split at adj <;> contradiction
    case midpoint i b =>
      subst i
      exact left_tail a c b p q sep near fits joint
  case inr.inr a c =>
    have sep : a≠c := by intro e; simp [e,natural,siteDist,rightPrice] at far
    cases M <;> simp [natural,siteDist,rightPrice] at adj
    case right i => split at adj <;> contradiction
    case midpoint i b =>
      subst b
      exact right_tail a c i p q sep near fits joint
end JointCheck

end Multiflow.DoubleClique.Island.ExteriorPrice
