import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFiniteTable

/-! A chord-three split would give exterior price minus five. At one of
the four endpoint trial centers the star is too cheap, or its slack-two
extension has an unowned natural three-price endpoint or another price
above one. The finite calculation uses only equality of root coordinates. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
namespace ThreeScan
variable {n m : ℕ}

/-- At a natural center, the terminal owning a price-three edge must be
the physical true-arm terminal. -/
def Own (s : Terminal n m) : Site n m → Prop
  | .left a => Sum.inl a = s
  | .right b => Sum.inr b = s
  | _ => True

def Slot (owned : Prop) (a b c : ℕ) : Prop := a=3 → b≤1 ∧ c≤1 ∧ owned

def Trial (s : Terminal n m) (p q r z : Site n m) : Prop :=
  let a := siteDist z p
  let b := siteDist z q
  let c := siteDist z r
  let total := siteDist z (natural s) + a + b + c
  7 ≤ total ∧ (total=7 → Slot (Own s z) a b c ∧ Slot (Own s z) b a c ∧ Slot (Own s z) c a b)

-- Distinct labels have no ordering in the site graph. Enumerate the
-- equality partitions of each color after separating the site constructors.
open Lean Elab Tactic Meta
local elab "check_partition" : tactic => withMainContext do
  let mut types : Array Expr := #[]
  let mut vars : Array FVarId := #[]
  for decl in ← getLCtx do
    let type ← whnf decl.type
    if type.isAppOfArity ``Fin 1 then
      types := types.push type
      vars := vars.push decl.fvarId
  let names := (Array.range types.size).map fun i => mkIdent (Name.mkSimple ("coord" ++ toString i))
  let mut renamed ← getMainGoal
  for i in [:vars.size] do renamed ← renamed.rename vars[i]! names[i]!.getId
  replaceMainGoal [renamed]
  for j in [:types.size] do
    for i in [:j] do
      if ← isDefEq types[i]! types[j]! then
        let l := names[i]!
        let r := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $l = $r <;> try subst $r)))
  let fee := mkIdent `fee
  let hs := mkIdent `hs
  let hp := mkIdent `hp
  let hq := mkIdent `hq
  let hr := mkIdent `hr
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $fee:ident)
    | (solve | simp [Trial,Slot,Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hs:ident)
    | (solve | simp [Trial,Slot,Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hp:ident)
    | (solve | simp [Trial,Slot,Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hq:ident)
    | (solve | simp [Trial,Slot,Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hr:ident)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- All part sizes, both true-root colors, all three-site equality patterns
and every chord-three pairing are covered by four concrete trials. -/
theorem four_trials (s : Terminal n m) (p q r : Site n m)
    (fee : siteDist (natural s) p + siteDist q r = 3)
    (hc : Trial s p q r .center) (hs : Trial s p q r (natural s)) (hp : Trial s p q r p)
    (hq : Trial s p q r q) (hr : Trial s p q r r) : False := by
  cases s <;> cases p <;> cases q <;> cases r <;>
    first
    | (solve | simp [Trial,Slot,Own,natural,siteDist,leftPrice,rightPrice] at hc)
    | (solve | simp [natural,siteDist,leftPrice,rightPrice] at fee)
    | check_partition

end ThreeScan
end Multiflow.DoubleClique.Island.ExteriorPrice
