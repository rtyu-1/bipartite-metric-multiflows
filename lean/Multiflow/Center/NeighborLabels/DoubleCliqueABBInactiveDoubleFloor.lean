import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborRoot

/-! A double-arm blocker transported across the inactive port of an ABB
star leaves a center and two equal natural labels. One uncrossing with an
opposite nomination bounds the price for each possible blocker root. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm JointCheck SitePrice CornerCheck
variable {n m : ℕ}

private def pairFloor (s : Terminal n m) (U V : Triple n m) : ℤ :=
  2*strongLow s (pair meet U V) + strongLow s (pair join U V) + strongLow s (pair join V U)

private def doubleFloors (s b d : Terminal n m) : Prop :=
  0 ≤ pairFloor s (.center,natural s,natural s) (natural s,natural b,natural b) ∧
  -6 ≤ pairFloor s (.center,natural b,natural b) (natural d,natural d,natural s)

private theorem mapped_floors (e : LabelMap n m N M) (s b d : Terminal n m) :
    doubleFloors (e.term s) (e.term b) (e.term d) ↔ doubleFloors s b d := by
  have tri (x y z : Terminal n m) : (natural (e.term x),natural (e.term y),natural (e.term z)) =
      e.triple (natural x,natural y,natural z) := by simp [LabelMap.triple,e.root]
  have ctr (x : Terminal n m) : (Site.center,natural (e.term x),natural (e.term x)) =
      e.triple (.center,natural x,natural x) := by simp [LabelMap.triple,e.root,e.center]
  simp only [doubleFloors,pairFloor,tri,ctr,e.triple_meet,e.triple_join,e.strongLow_eq]

private theorem floors (s c b d : Terminal n m) (sc : dist s c=2) (sb : dist s b=1)
    (sd : dist s d=1) (bd : b≠d) : doubleFloors s b d := by
  apply transfer_four (fun s _ b d _ => doubleFloors s b d) (fun e s _ b d _ => mapped_floors e s b d)
    _ s c b d sc sb sd bd (natural s,natural s,natural s)
  intro _
  unfold doubleFloors pairFloor
  decide +kernel

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- The price of the transported double-arm row exceeds the budget
available at the two possible blocker roots. -/
theorem SingleArm.abb_inactive_double_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (c b d : Terminal n m)
    (sc : dist s c=2) (sb : dist s b=1) (sd : dist s d=1) (bd : b≠d)
    (bj : S.price (barrierRow s b j) = -2) (dk : S.price (barrierRow s d k) = -2) :
    0 < S.price (neighborRow j .center (natural s)) ∧
    -2 < S.price (neighborRow j .center (natural b)) := by
  obtain ⟨_,_,_,table,_⟩ := S.finite_table dual
  have check := floors s c b d sc sb sd bd
  obtain ⟨one,two⟩ := check
  unfold pairFloor at one two
  have run := strongPair_at_ports S hn hm dual table j i k ij.symm jk ik
  have h := run (neighborRow j .center (natural s)) (barrierRow s b j)
  have f := run (neighborRow j .center (natural b)) (barrierRow s d k)
  simp only [strongPair,neighborRow,barrierRow,barrier,if_pos rfl,ite_true,if_neg ij.symm,if_neg jk,
    if_neg jk.symm,if_neg ik.symm] at h f
  change _ ≤ 2*(S.price (neighborRow j .center (natural s)) + S.price (barrierRow s b j)) at h
  change _ ≤ 2*(S.price (neighborRow j .center (natural b)) + S.price (barrierRow s d k)) at f
  rw [bj] at h
  rw [dk] at f
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
