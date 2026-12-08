import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerGuided
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoCornerOrbits

/-! Finite verification using the two fixed arm-side roots plus at most
three additional coordinates of either color. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm

open Lean Elab Tactic Meta
local elab "split_corner_names" : tactic => withMainContext do
  let mut names : Array (TSyntax `ident) := #[]
  let mut goal ← getMainGoal
  for d in ← getLCtx do
    if (← whnf d.type).isAppOfArity ``Fin 1 then
      let nm := mkIdent (Name.mkSimple ("coord" ++ toString names.size))
      goal ← goal.rename d.fvarId nm.getId
      names := names.push nm
  replaceMainGoal [goal]
  for nm in names do evalTactic (← `(tactic| all_goals fin_cases $nm:ident))

private instance decideSites {n m} {P : Site n m → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .center ∧ (∀ i, P (.left i)) ∧ (∀ j, P (.right j)) ∧ (∀ i j, P (.midpoint i j))) (by
    constructor
    · rintro ⟨a,b,c,d⟩ x; cases x <;> first | exact a | apply b | apply c | apply d
    · exact fun h => ⟨h _,fun _ => h _,fun _ => h _,fun _ _ => h _⟩)

-- A normalized triple uses the other root names in order of first appearance.
-- Each branch checks at most 24 third labels, using the shorter uncrossing
-- certificates first.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem inspect : ∀ (p q r : Site 5 3),
    OrderedCorner (p,q,r) → guidedCheck (.inl 0) (.inl 1) (p,q,r) := by
  intro p q
  cases p <;> cases q <;> split_corner_names
  all_goals decide +kernel

theorem twoCorner_compact (p q r : Site 5 3) : TwoCornerCheck (.inl 0) (.inl 1) (p,q,r) := by
  obtain ⟨⟨x,y,z⟩,ordered,transport⟩ := orderedCorner_cover (p,q,r)
  exact transport.mp (guided_ok_le _ _ _ (inspect x y z ordered))

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
