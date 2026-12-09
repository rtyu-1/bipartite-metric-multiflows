import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBounds

/-! The two ends of a unit split chord. Restoring the star at its four
specified labels restricts the remote labels even before a second split
witness is considered. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm JointCheck
variable {n m : ℕ}

namespace JointCheck
open SitePrice

/-- On the true arm the unit chord leads to an incident midpoint.
On the remote pair it joins a same-side natural root to one of its
midpoints. The distances 3 and 4 distinguish these two labels. -/
def UnitChord (s : Terminal n m) (p q r : Site n m) : Prop :=
  (siteDist (natural s) p = 1 ∧ q = r ∧ 3 ≤ siteDist (natural s) q) ∨
  (p = natural s ∧ siteDist q r = 1 ∧
    ((siteDist (natural s) q = 4 ∧ siteDist (natural s) r = 3) ∨
      (siteDist (natural s) q = 3 ∧ siteDist (natural s) r = 4)))

def nextBound (s : Terminal n m) (Y Z : Triple n m) : ℤ :=
  if Z = Y then secondFee s Y else low s Z

def nextPass (s : Terminal n m) (X Y : Triple n m) : Prop :=
  2 * nextBound s Y (pair meet X Y) + nextBound s Y (pair join X Y) +
    nextBound s Y (pair join Y X) ≤ 2 * (-3 + secondFee s Y)

open Lean Elab Tactic Meta

local elab "unit_chord_cases" : tactic => withMainContext do
  let mut coords : Array (FVarId × Expr) := #[]
  for decl in ← getLCtx do
    let t ← whnf decl.type
    if t.isAppOfArity ``Fin 1 then coords := coords.push (decl.fvarId,t)
  let names := (Array.range coords.size).map fun i => mkIdent (Name.mkSimple ("chordCoord" ++ toString i))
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
  let joint := mkIdent `joint
  let unit := mkIdent `unit
  let fits := mkIdent `fits
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [siteDist,natural,leftPrice,rightPrice, *,eq_comm] at $unit:ident)
    | (solve | simp [UnitChord,siteDist,natural,leftPrice,rightPrice, *,eq_comm])
    | (solve | simp [low,test,misturn,owned,SingleArm.central,siteDist,natural,
        leftPrice,rightPrice,max_def, *,eq_comm] at $fits:ident)
    | (solve | simp [*, eq_comm] at $sep:ident)
    | (solve | simp [secondFee,low,test,misturn,owned,central,natural,
        siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at $fits:ident)
    | (solve | simp [nextPass,nextBound,secondFee,pair,SitePrice.meet,SitePrice.join,low,test,misturn,owned,
        central,natural,siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at $joint:ident)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unit_chord_of_tests (s : Terminal n m) (p q r : Site n m)
    (unit : siteDist (natural s) p + siteDist q r = 1)
    (fits : low s (p,q,r) ≤ -3) : UnitChord s p q r := by
  by_cases same : q = r
  · subst r
    cases s <;> cases p <;> cases q <;> unit_chord_cases
  · have pos : 0 < siteDist q r := Nat.pos_of_ne_zero (fun h => same ((siteDist_eq_zero _ _).mp h))
    have own := (siteDist_eq_zero _ _).mp (show siteDist (natural s) p = 0 by omega)
    subst p
    cases s <;> cases q <;> cases r <;> unit_chord_cases

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem no_remote_left (s c : Fin n) (d : Fin m) (p q r : Site n m) (sep : s ≠ c)
    (shape : p = r ∨ q = .left s) (fits : low (.inl s) (p,q,r) ≤ secondFee (.inl s) (p,q,r))
    (joint : nextPass (.inl s) (.left s,.midpoint c d,.left c) (p,q,r)) : False := by
  rcases shape with rfl | rfl
  · cases p <;> cases q <;> unit_chord_cases
  · cases p <;> cases r <;> unit_chord_cases

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem no_remote_right (s c : Fin m) (d : Fin n) (p q r : Site n m) (sep : s ≠ c)
    (shape : p = r ∨ q = .right s) (fits : low (.inr s) (p,q,r) ≤ secondFee (.inr s) (p,q,r))
    (joint : nextPass (.inr s) (.right s,.midpoint d c,.right c) (p,q,r)) : False := by
  rcases shape with rfl | rfl
  · cases p <;> cases q <;> unit_chord_cases
  · cases p <;> cases r <;> unit_chord_cases

end JointCheck

private theorem no_remote (s : Terminal n m) (M C : Site n m) (Y : Triple n m)
    (far : siteDist (natural s) C = 4) (adj : siteDist M C = 1)
    (shape : Y.1 = Y.2.2 ∨ Y.2.1 = natural s) (fits : low s Y ≤ secondFee s Y)
    (joint : JointCheck.nextPass s (natural s,M,C) Y) : False := by
  cases s with
  | inl a =>
    cases C with
    | left c =>
      have sep : a ≠ c := by intro e; simp [natural,siteDist,leftPrice,e] at far
      cases M with
      | midpoint x y =>
        by_cases e : c = x
        · subst x
          exact JointCheck.no_remote_left a c y _ _ _ sep shape fits joint
        · simp [siteDist,leftPrice,e] at adj
      | center | right => simp [siteDist,rightPrice] at adj
      | left b => simp [siteDist,leftPrice] at adj; split at adj <;> contradiction
    | center | right => simp [natural,siteDist,leftPrice] at far
    | midpoint a' b => simp [natural,siteDist,leftPrice] at far; split at far <;> contradiction
  | inr a =>
    cases C with
    | right c =>
      have sep : a ≠ c := by intro e; simp [natural,siteDist,rightPrice,e] at far
      cases M with
      | midpoint x y =>
        by_cases e : c = y
        · subst y
          exact JointCheck.no_remote_right a c x _ _ _ sep shape fits joint
        · simp [siteDist,rightPrice,e] at adj
      | center | left => simp [siteDist,leftPrice] at adj
      | right b => simp [siteDist,rightPrice] at adj; split at adj <;> contradiction
    | center | left => simp [natural,siteDist,rightPrice] at far
    | midpoint a' b => simp [natural,siteDist,rightPrice] at far; split at far <;> contradiction


end Multiflow.DoubleClique.Island.ExteriorPrice
