import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeRoutes

/-! Centering a (2,b,c) tight trial with b+c=4 against the original
three-price pin leaves too little to restore a noncentral original pin. -/
namespace Multiflow.DoubleClique.Island.PriceThree
open SitePrice (meet)
variable {n m : ℕ}
open Lean Elab Tactic Meta

local elab "partition_roots" : tactic => withMainContext do
  let mut cs : Array (Expr × FVarId) := #[]
  for decl in ← getLCtx do
    let ty ← whnf decl.type
    if ty.isAppOfArity ``Fin 1 then cs := cs.push (ty,decl.fvarId)
  let names := (Array.range cs.size).map fun k => mkIdent (Name.mkSimple ("root" ++ toString k))
  let mut goal ← getMainGoal
  for k in [:cs.size] do goal ← goal.rename cs[k]!.2 names[k]!.getId
  replaceMainGoal [goal]
  for j in [:cs.size] do
    for i in [:j] do
      if ← isDefEq cs[i]!.1 cs[j]!.1 then
        let l := names[i]!
        let r := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $l = $r <;> try subst $r)))
  evalTactic (← `(tactic| all_goals simp_all [meet,natural,siteDist,leftPrice,rightPrice,eq_comm]))

private theorem projected_diameter (s : Terminal n m) (u v : Site n m) :
    siteDist (meet (natural s) u) (meet (natural s) v) ≤ 2 := by
  cases s <;> cases u <;> cases v <;> partition_roots

set_option maxHeartbeats 0 in
private theorem cheap_projection {x y : Site n m} {s t : Terminal n m} (pair : RootPair x y s t)
    (u v p : Site n m) (two : siteDist u v=2)
    (path : siteDist (natural s) u + siteDist u v + siteDist v (natural t)=4)
    (small : siteDist u p ≤ 2) (seen : siteDist u p ≤ siteDist (natural s) u)
    (pos : 0 < siteDist u p) :
    (meet x u ≠ .center ∨ meet y v ≠ .center) ∧
    siteDist (meet x u) (meet y v) ≤ 2 ∧
    (siteDist (meet x u) (meet y v)=2 → siteDist (meet x u) (meet x p)≤1) := by
  cases pair <;> cases u <;> cases v <;> cases p <;> partition_roots

theorem initial_meet_budget {x y : Site n m} {s t : Terminal n m} (pair : RootPair x y s t)
    (u v p q : Site n m) (two : siteDist u v=2)
    (path : siteDist (natural s) u + siteDist u v + siteDist v (natural t)=4)
    (sides : siteDist u p + siteDist u q=4) (bp : siteDist u p≤3) (bq : siteDist u q≤3)
    (turn : min (siteDist u p) (siteDist u q) ≤ siteDist (natural s) u) :
    (meet x u ≠ .center ∨ meet y v ≠ .center) ∧
      4*siteDist (meet x u) (meet y v) + siteDist (meet x u) (meet x p) + siteDist (meet x u) (meet x q) < 12 := by
  have dp := projected_diameter s u p
  have dq := projected_diameter s u q
  rw [←pair.natural_end] at dp dq
  rcases le_total (siteDist u p) (siteDist u q) with h|h
  · rw [min_eq_left h] at turn
    obtain ⟨ordinary,hi,one⟩ := cheap_projection pair u v p two path (by omega) turn (by omega)
    exact ⟨ordinary,by by_cases eq : siteDist (meet x u) (meet y v)=2 <;> omega⟩
  · rw [min_eq_right h] at turn
    obtain ⟨ordinary,hi,one⟩ := cheap_projection pair u v q two path (by omega) turn (by omega)
    exact ⟨ordinary,by by_cases eq : siteDist (meet x u) (meet y v)=2 <;> omega⟩

end Multiflow.DoubleClique.Island.PriceThree
