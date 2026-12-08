import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor

/-! An opposite-bank nomination b at an AAB source excludes a transported
row with repeated value b at a different receiving terminal t. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck CornerCheck
open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

private def repeatedMeet (s c t b : Terminal n m) : Prop :=
  1 ≤ cornerBound s c 3 (pair meet (natural b,natural b,natural s) (natural t,natural b,natural b))

private theorem repeated_mapped (e : LabelMap n m p q) (s c t b : Terminal n m) :
    repeatedMeet (e.term s) (e.term c) (e.term t) (e.term b) ↔ repeatedMeet s c t b := by
  have named (u v w : Terminal n m) : (natural (e.term u),natural (e.term v),natural (e.term w)) =
      e.triple (natural u,natural v,natural w) := by simp [LabelMap.triple,e.root]
  simp only [repeatedMeet,named,e.triple_meet,mapped_bound]

private theorem repeated_check (s c t b : Terminal n m) (sc : dist s c=2) (st : dist s t=1)
    (sb : dist s b=1) (bt : b≠t) : repeatedMeet s c t b := by
  apply transfer_four (fun s c t b _ => repeatedMeet s c t b)
    (fun e s c t b _ => repeated_mapped e s c t b) _ s c t b sc st sb bt.symm (natural s,natural s,natural s)
  intro _
  unfold repeatedMeet
  exact of_decide_eq_true rfl

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- At the receiver's own natural site, the repeated label of the
transported row cannot be the different opposite nomination of the source. -/
theorem SingleArm.aab_repeated_far_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (c b t : Terminal n m) (sc : dist s c=2) (sb : dist s b=1) (st : dist s t=1) (bt : b≠t)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (pk : S.price (barrierRow s b k) = -2) :
    4 ≤ S.price (neighborRow i (natural t) (natural b)) := by
  let X := barrierRow s b k
  let U := neighborRow i (natural t) (natural b)
  let M := pairRows meet X U
  let read (Z : Row n m) : Triple n m := (Z i,Z j,Z k)
  have x : read X = (natural b,natural b,natural s) := by simp [read,X,barrierRow,barrier,ik.symm,jk.symm]
  have u : read U = (natural t,natural b,natural b) := by simp [read,U,neighborRow,ij,ik]
  have low := S.cornerBound_sound hn hm dual c i j k ij ik jk pi pj 3 M
  change cornerBound s c 3 (pair meet (read X) (read U)) ≤ S.price M at low
  rw [x,u] at low
  have meetFee := (repeated_check s c t b sc st sb bt).trans low
  have xu : pairRows join X U = X := by
    funext l; by_cases e : k=l <;> simp [X,pairRows,barrierRow,barrier,e,natural_join]
  have ux : pairRows join U X = U := by
    funext l; by_cases e : i=l <;> simp [U,pairRows,neighborRow,e,natural_join]
  have unc := S.uncross X U
  rw [xu,ux,show S.price X = -2 from pk] at unc
  change 2*S.price M + -2 + S.price U ≤ 2*(-2 + S.price U) at unc
  change 4 ≤ S.price U
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
