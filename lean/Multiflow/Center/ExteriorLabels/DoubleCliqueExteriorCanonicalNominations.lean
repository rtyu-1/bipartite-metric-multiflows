import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPair

/-! Compatibility of two canonical split witnesses on different ports.
Restoring their uncrossed rows forbids a center nomination and restricts
how a midpoint can meet the other nominated label. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice SingleArm JointCheck
variable {n m : ℕ}

namespace JointCheck

private def seedBound (s : Terminal n m) (X Y U : Triple n m) : ℤ :=
  if U = X ∨ U = Y then -2 else low s U

private def pairTest (s : Terminal n m) (x y : Site n m) : Prop :=
  let X := (natural s,x,x)
  let Y := (y,natural s,y)
  let b := seedBound s X Y
  let M := pair meet X Y
  let L := pair join X Y
  let R := pair join Y X
  2 * b M + b L + b R ≤ -8 ∧
    2 * b (pair meet Y L) + b (pair join Y L) + b (pair join L Y) ≤
      2 * (-2 + (-8 - 2 * b M - b R))

/-- A midpoint can occur alongside a natural nomination only if the
nomination belongs to the true arm's side and is distance three away.
Two midpoint nominations share exactly one root coordinate. -/
def nominationConditions (s : Terminal n m) (x y : Site n m) : Prop :=
  x ≠ .center ∧ (siteDist (natural s) x = 3 →
    ((siteDist (natural s) y = 4 ∧ siteDist x y = 3) ∨
     (siteDist (natural s) y = 3 ∧ siteDist x (join x y) = 1)))

open Lean Elab Tactic Meta
local elab "nomination_coordinates" : tactic => withMainContext do
  let mut coords : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    let t ← whnf d.type
    if t.isAppOfArity ``Fin 1 then coords := coords.push (d.fvarId,t)
  let names := (Array.range coords.size).map fun i => mkIdent (Name.mkSimple ("rootIx" ++ toString i))
  let mut goal ← getMainGoal
  for i in [:coords.size] do goal ← goal.rename coords[i]!.1 names[i]!.getId
  replaceMainGoal [goal]
  for j in [:coords.size] do
    for i in [:j] do
      if ← isDefEq coords[i]!.2 coords[j]!.2 then
        let a := names[i]!
        let b := names[j]!
        evalTactic (← `(tactic| all_goals try (by_cases h : $a = $b <;> try subst $b)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pair_nominations (s : Terminal n m) (x y : Site n m)
    (sharpX : low s (natural s,x,x) ≤ -2) (sharpY : low s (y,natural s,y) ≤ -2)
    (allowed : pairTest s x y) : nominationConditions s x y := by
  cases s <;> cases x <;> cases y <;> nomination_coordinates <;> first
    | (solve | simp [nominationConditions,natural,join,siteDist,leftPrice,rightPrice, *,eq_comm])
    | (solve | simp [low,test,misturn,owned,central,natural,siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at sharpX)
    | (solve | simp [low,test,misturn,owned,central,natural,siteDist,leftPrice,rightPrice,max_def, *,eq_comm] at sharpY)
    | (solve | simp [pairTest,seedBound,pair,meet,join,low,test,misturn,owned,central,natural,siteDist,
        leftPrice,rightPrice,max_def, *,eq_comm] at allowed)

end JointCheck

/-- These constraints concern the two witnesses of the same physical star.
The third port index is chosen internally. -/
theorem SingleArm.canonical_nominations {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i j : Fin 3) (ij : i ≠ j)
    (x y : Site n m) (wi : W i = barrier s x i) (wj : W j = barrier s y j) :
    nominationConditions s x y := by
  obtain ⟨k,ik,jk⟩ := (by decide +kernel :
    ∀ i j : Fin 3, ∃ k : Fin 3, i≠k ∧ j≠k) i j
  let read (U : Row n m) : Triple n m := (U i,U j,U k)
  have inj : Function.Injective read := by
    intro U V h
    have a := congrArg Prod.fst h
    have b := congrArg (fun z : Triple n m => z.2.1) h
    have c := congrArg (fun z : Triple n m => z.2.2) h
    have cover : ∀ i j k l : Fin 3, i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k := by decide +kernel
    funext l
    rcases cover i j k l ij ik jk with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  have first : read (W i) = (natural s,x,x) := by simp [read,wi,barrier,ij,ik]
  have second : read (W j) = (y,natural s,y) := by simp [read,wj,barrier,ij.symm,jk]
  have cx := (T.seed_normal_iff i).mpr ⟨x,wi⟩
  have cy := (T.seed_normal_iff j).mpr ⟨y,wj⟩
  have restore (U : Row n m) : low s (read U) ≤ S.price U :=
    low_at_ports S dual law i j k ij ik jk U
  have bound (U : Row n m) : JointCheck.seedBound s (read (W i)) (read (W j)) (read U) ≤ S.price U := by
    unfold JointCheck.seedBound
    split
    next hit =>
      rcases hit with hi | hj
      · rw [inj hi,cx]
      · rw [inj hj,cy]
    next => exact restore U
  apply JointCheck.pair_nominations
  · rw [← first,← cx]
    exact restore _
  · rw [← second,← cy]
    exact restore _
  · have hm := bound (pairRows meet (W i) (W j))
    have hl := bound (pairRows join (W i) (W j))
    have hr := bound (pairRows join (W j) (W i))
    let L := pairRows join (W i) (W j)
    have u := T.uncross (W i) (W j)
    have nested := T.uncross (W j) L
    have hN := bound (pairRows meet (W j) L)
    have hP := bound (pairRows join (W j) L)
    have hQ := bound (pairRows join L (W j))
    let b (U : Row n m) := JointCheck.seedBound s (read (W i)) (read (W j)) (read U)
    unfold JointCheck.pairTest
    rw [← first,← second]
    change 2*b (pairRows meet (W i) (W j)) + b L + b (pairRows join (W j) (W i)) ≤ -8 ∧
      2*b (pairRows meet (W j) L) + b (pairRows join (W j) L) + b (pairRows join L (W j)) ≤
        2*(-2 + (-8 - 2*b (pairRows meet (W i) (W j)) - b (pairRows join (W j) (W i))))
    dsimp only [b,L] at *
    constructor <;> omega

/-- A second uncrossing forbids any opposite natural nomination beside a
midpoint, even if the two labels share the opposite root. -/
theorem SingleArm.no_opposite_midpoint {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i j : Fin 3) (ij : i ≠ j)
    (x : Site n m) (t : Terminal n m) (wi : W i = barrier s x i) (wj : W j = barrierRow s t j)
    (mid : siteDist (natural s) x = 3) (op : dist s t = 1) : False := by
  have h := (S.canonical_nominations dual law T i j ij x (natural t) wi wj).2 mid
  rw [natural_distance,op] at h
  rcases h with h | h <;> omega

end Multiflow.DoubleClique.Island.ExteriorPrice
