import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor

/-! When the opposite nomination at an AAB source is the receiver's
terminal, its barrier excludes a transported root on the receiver's bank.
Only the transport row at the receiver's own natural site is needed. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck CornerCheck
open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
open private other_bank from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
variable {n m : ℕ}

private def meetCheck (s c t d : Terminal n m) : Prop :=
  1 ≤ cornerBound s c 3 (pair meet (natural t,natural t,natural s) (natural t,natural d,natural d))

private theorem mapped (e : LabelMap n m a b) (s c t d : Terminal n m) :
    meetCheck (e.term s) (e.term c) (e.term t) (e.term d) ↔ meetCheck s c t d := by
  have triple (p q r : Terminal n m) : (natural (e.term p),natural (e.term q),natural (e.term r)) =
      e.triple (natural p,natural q,natural r) := by simp [LabelMap.triple,e.root]
  simp only [meetCheck,triple,e.triple_meet,mapped_bound]

private theorem check_names (s c t d : Terminal n m) (sc : dist s c=2)
    (st : dist s t=1) (td : dist t d=2) : meetCheck s c t d := by
  have sd := (other_bank s t d st td).1
  have ne : t≠d := by intro e; subst d; cases t <;> simp [dist] at td
  apply transfer_four (fun s c t d _ => meetCheck s c t d) (fun e s c t d _ => mapped e s c t d)
    _ s c t d sc st sd ne (natural s,natural s,natural s)
  intro _
  unfold meetCheck
  decide +kernel

variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

/-- The transported row (t,d,d) has exterior price at least four if the
third nomination is the actual root t and d is a different root on its bank. -/
theorem SingleArm.aab_root_transport_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (c d : Terminal n m)
    (sc : dist s c=2) (st : dist s t=1) (td : dist t d=2)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (pk : S.price (barrierRow s t k) = -2) :
    4 ≤ S.price (neighborRow i (natural t) (natural d)) := by
  let R := barrierRow s t k
  let U := neighborRow i (natural t) (natural d)
  let M := pairRows meet R U
  let read (X : Row n m) : Triple n m := (X i,X j,X k)
  have low := S.cornerBound_sound hn hm dual c i j k ij ik jk pi pj 3 M
  change cornerBound s c 3 (read M) ≤ S.price M at low
  have r : read R = (natural t,natural t,natural s) := by
    simp [read,R,barrierRow,barrier,ik.symm,jk.symm]
  have u : read U = (natural t,natural d,natural d) := by simp [read,U,neighborRow,ij,ik]
  have m : read M = pair meet (read R) (read U) := rfl
  rw [m,r,u] at low
  have bound := (check_names s c t d sc st td).trans low
  have joinR : pairRows join R U = R := by
    funext l
    by_cases eq : k=l <;> simp [R,pairRows,barrierRow,barrier,eq,natural_join]
  have joinU : pairRows join U R = U := by
    funext l
    by_cases eq : i=l <;> simp [U,pairRows,neighborRow,eq,natural_join]
  have unc := S.uncross R U
  rw [joinR,joinU,show S.price R = -2 from pk] at unc
  change 2*S.price M + -2 + S.price U ≤ 2*(-2 + S.price U) at unc
  change 4 ≤ S.price U
  omega

/-- On the same original saturated stock, an exact nonshared receiver
witness cannot nominate d when the source's exceptional nomination is t. -/
theorem SingleArm.aab_root_receiver_deficit_ne_two (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h l : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (lh : l≠h)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (c d : Terminal n m) (sc : dist s c=2) (st : dist s t=1) (td : dist t d=2)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (pk : S.price (barrierRow s t k) = -2) (far : T.price (barrierRow t d l) = -2)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (spare : ∀ q, q≠i → load F (D.arm (port q)) < B.c (D.arm (port q))) :
    T.deficit F (barrierRow t d l) ≠ 2 := by
  intro tight
  have low := S.aab_root_transport_floor hn hm dual i j k ij ik jk c d sc st td pi pj pk
  have up := S.neighbor_transport T i h l lh across back (natural d) far F valid sat tight spare (natural t)
  obtain ⟨sd,dt⟩ := other_bank s t d st td
  rw [natural_self,natural_distance,natural_distance,sd,dt] at up
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
