import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeOwner

/-! In any split witness at exterior price minus four, the two ordinary
ports paired with each other have identical labels. This calculation uses
the already established price-four gate and the two local price-three rules. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
namespace PairScan
variable {n m : ℕ}

def FourSlot (d a b c : ℕ) : Prop := a=4 → d=2 ∧ b=0 ∧ c=0

def Trial (s : Terminal n m) (p q r z : Site n m) : Prop :=
  let d := siteDist z (natural s)
  let a := siteDist z p
  let b := siteDist z q
  let c := siteDist z r
  let total := d+a+b+c
  6 ≤ total ∧ (total=6 →
    (ThreeScan.Slot (ThreeScan.Own s z) a b c ∧ ThreeScan.Slot (ThreeScan.Own s z) b a c ∧ ThreeScan.Slot (ThreeScan.Own s z) c a b) ∧
    (FourSlot d a b c ∧ FourSlot d b a c ∧ FourSlot d c a b))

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
  let ne := mkIdent `ne
  let fee := mkIdent `fee
  let hs := mkIdent `hs
  let hp := mkIdent `hp
  let hq := mkIdent `hq
  let hr := mkIdent `hr
  evalTactic (← `(tactic| all_goals first
    | (solve | simp [*] at $ne:ident)
    | (solve | simp [natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $fee:ident)
    | (solve | simp [Trial,FourSlot,ThreeScan.Slot,ThreeScan.Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hs:ident)
    | (solve | simp [Trial,FourSlot,ThreeScan.Slot,ThreeScan.Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hp:ident)
    | (solve | simp [Trial,FourSlot,ThreeScan.Slot,ThreeScan.Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hq:ident)
    | (solve | simp [Trial,FourSlot,ThreeScan.Slot,ThreeScan.Own,natural,siteDist,leftPrice,rightPrice, *, eq_comm] at $hr:ident)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem equal_tails (s : Terminal n m) (p q r : Site n m)
    (fee : siteDist (natural s) p + siteDist q r = 2)
    (hc : Trial s p q r .center) (hs : Trial s p q r (natural s)) (hp : Trial s p q r p)
    (hq : Trial s p q r q) (hr : Trial s p q r r) : q=r := by
  by_contra ne
  cases s <;> cases p <;> cases q <;> cases r <;>
    first
    | (solve | simp at ne)
    | (solve | simp [Trial,FourSlot,ThreeScan.Slot,ThreeScan.Own,natural,siteDist,leftPrice,rightPrice] at hc)
    | (solve | simp [natural,siteDist,leftPrice,rightPrice] at fee)
    | check_partition

end PairScan
end Multiflow.DoubleClique.Island.ExteriorPrice
