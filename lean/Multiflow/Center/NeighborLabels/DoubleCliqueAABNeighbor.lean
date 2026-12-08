import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor

/-! A nonshared opposite nomination at the receiver constrains the
inactive nomination of the neighboring AAB star. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck CornerCheck
open private namePair from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

private def meetCheck (s c t b : Terminal n m) : Prop :=
  1 ≤ cornerBound s c 1 (pair meet (natural b,natural b,natural s) (natural t,natural s,natural s))

set_option maxHeartbeats 0 in
private theorem compact : meetCheck (n:=2) (m:=2) (.inl 0) (.inl 1) (.inr 0) (.inr 1) := by
  unfold meetCheck
  exact of_decide_eq_true rfl

private theorem mapped (e : LabelMap n m p q) (s c t b : Terminal n m) :
    meetCheck (e.term s) (e.term c) (e.term t) (e.term b) ↔ meetCheck s c t b := by
  have three (p q r : Terminal n m) : (natural (e.term p),natural (e.term q),natural (e.term r)) =
      e.triple (natural p,natural q,natural r) := by simp [LabelMap.triple,e.root]
  simp only [meetCheck,three,e.triple_meet,mapped_bound]

private theorem left_check (s c : Fin n) (t b : Fin m) (sc : s≠c) (bt : b≠t) :
    meetCheck (.inl s) (.inl c) (.inr t) (.inr b) :=
  (mapped (LabelMap.rename (namePair s c sc) (namePair t b bt.symm)) (.inl 0) (.inl 1) (.inr 0) (.inr 1)).mpr compact

private theorem meet_bound (s c t b : Terminal n m) (sc : dist s c = 2) (st : dist s t=1)
    (sb : dist s b=1) (bt : b≠t) : meetCheck s c t b := by
  have impossible {l} (u v : Fin l) : (if u=v then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases c <;> cases t <;> cases b <;> first
    | (solve | simp [dist] at sc) | (solve | simp [dist,impossible] at st) | (solve | simp [dist,impossible] at sb) | skip
  case inl.inl.inr.inr s c t b =>
    exact left_check s c t b (fun h => by simp [dist,h] at sc) (fun h => bt (congrArg Sum.inr h))
  case inr.inr.inl.inl s c t b =>
    exact (mapped LabelMap.swap (.inl s) (.inl c) (.inr t) (.inr b)).mpr
      (left_check s c t b (fun h => by simp [dist,h] at sc) (fun h => bt (congrArg Sum.inl h)))

variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} {D : FourFork B.G B.c v} {E : FourFork B.G B.c w}
  {s t : Terminal n m}

/-- At a receiver with an opposite actual root, an exact nonshared
opposite nomination forces that root to be the inactive AAB nomination. -/
theorem SingleArm.aab_receiver_opposite_eq (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h l : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (lh : l≠h)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (c b a : Terminal n m) (sc : dist s c=2) (sb : dist s b=1) (st : dist s t=1) (op : dist t a=1)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (pk : S.price (barrierRow s b k) = -2) (sharp : T.price (barrierRow t a l) = -2)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tight : T.deficit F (barrierRow t a l) = 2)
    (spare : ∀ u, u≠i → load F (D.arm (port u)) < B.c (D.arm (port u))) : b=t := by
  by_contra bt
  have eq := S.exact_neighbor_nomination T hn hm dual i h l lh across back a st op sharp F feas sat tight spare
  subst a
  let U := neighborRow i (natural t) (natural s)
  let R := barrierRow s b k
  let M := pairRows meet R U
  let read (Z : Row n m) : Triple n m := (Z i,Z j,Z k)
  have u : read U = (natural t,natural s,natural s) := by simp [read,U,neighborRow,ij,ik]
  have r : read R = (natural b,natural b,natural s) := by simp [read,R,barrierRow,barrier,ik.symm,jk.symm]
  have bound : cornerBound s c 1 (read M) ≤ S.price M := S.cornerBound_sound hn hm dual c i j k ij ik jk pi pj 1 M
  have m : read M = pair meet (read R) (read U) := rfl
  rw [m,r,u] at bound
  have low := (meet_bound _ _ _ _ sc st sb bt).trans bound
  have upper := S.neighbor_transport T i h l lh across back (natural s) sharp F feas sat tight spare (natural t)
  rw [natural_self,natural_self,natural_distance,st] at upper
  change S.price U ≤ _ at upper
  have ur : pairRows join U R = U := by
    funext p; by_cases e : i=p <;> simp [U,pairRows,neighborRow,e,natural_join]
  have ru : pairRows join R U = R := by
    funext p; by_cases e : k=p <;> simp [R,pairRows,barrierRow,barrier,e,natural_join]
  obtain ⟨_,_,_,V,_⟩ := S.finite_table dual
  have f := V.uncross R U
  rw [ru,ur,show S.price R = -2 from pk] at f
  change 2*S.price M + -2 + S.price U ≤ 2*(-2 + S.price U) at f
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
