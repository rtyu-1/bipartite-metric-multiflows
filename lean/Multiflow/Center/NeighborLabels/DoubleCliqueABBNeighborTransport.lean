import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor

/-! A sharp active port and a sharp opposite nomination at a second
port exclude that same nomination at an adjacent opposite-color arm.
Only three uncrossings at the original star are needed. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck CornerCheck
open private namePair from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

private def jointLower (s : Terminal n m) (P M : Triple n m) : ℤ :=
  2*strongLow s (pair meet P M) + strongLow s (pair join P M) + strongLow s (pair join M P)

private def transportCheck (s c t e : Terminal n m) : Prop :=
  let X := (natural s,natural c,natural c)
  let Z := (natural e,natural e,natural s)
  let U := (natural t,natural e,natural e)
  (-2 : ℤ) ≤ jointLower s (pair meet Z X) (pair meet Z U)

private theorem compact : transportCheck (n:=2) (m:=2) (.inl 0) (.inl 1) (.inr 0) (.inr 1) := by
  unfold transportCheck
  exact of_decide_eq_true rfl

private theorem mapped (f : LabelMap n m p q) (s c t e : Terminal n m) :
    transportCheck (f.term s) (f.term c) (f.term t) (f.term e) ↔ transportCheck s c t e := by
  have three (p q r : Terminal n m) : (natural (f.term p),natural (f.term q),natural (f.term r)) =
      f.triple (natural p,natural q,natural r) := by simp [LabelMap.triple,f.root]
  simp only [transportCheck,jointLower,three,f.triple_meet,f.triple_join,f.strongLow_eq]

private theorem left_check (s c : Fin n) (t e : Fin m) (sc : s≠c) (et : e≠t) :
    transportCheck (.inl s) (.inl c) (.inr t) (.inr e) :=
  (mapped (LabelMap.rename (namePair s c sc) (namePair t e et.symm)) (.inl 0) (.inl 1) (.inr 0) (.inr 1)).mpr compact

private theorem transport_check (s c t e : Terminal n m) (sc : dist s c=2) (st : dist s t=1)
    (se : dist s e=1) (et : e≠t) : transportCheck s c t e := by
  have impossible {l} (u v : Fin l) : (if u=v then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases c <;> cases t <;> cases e <;> first
    | (solve | simp [dist] at sc) | (solve | simp [dist,impossible] at st) | (solve | simp [dist,impossible] at se) | skip
  case inl.inl.inr.inr s c t e =>
    exact left_check s c t e (fun h => by simp [dist,h] at sc) (fun h => et (congrArg Sum.inr h))
  case inr.inr.inl.inl s c t e =>
    exact (mapped LabelMap.swap (.inl s) (.inl c) (.inr t) (.inr e)).mpr
      (left_check s c t e (fun h => by simp [dist,h] at sc) (fun h => et (congrArg Sum.inl h)))

variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} {D : FourFork B.G B.c v} {E : FourFork B.G B.c w}
  {s t : Terminal n m}

/-- The bound uses the near split witnesses at `i` and `k`. The third
port can have any nomination. -/
theorem SingleArm.abb_neighbor_transport_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i k : Fin 3) (ik : i≠k) (c e t : Terminal n m)
    (sc : dist s c=2) (se : dist s e=1) (st : dist s t=1) (et : e≠t)
    (pi : S.price (barrierRow s c i) = -2) (pk : S.price (barrierRow s e k) = -2) :
    4 ≤ S.price (neighborRow i (natural t) (natural e)) := by
  obtain ⟨j,ij,kj⟩ := (by decide +kernel : ∀ i k : Fin 3, ∃ j, i ≠ j ∧ k ≠ j) i k
  let read (V : Row n m) : Triple n m := (V i,V j,V k)
  let X := barrierRow s c i
  let Z := barrierRow s e k
  let U := neighborRow i (natural t) (natural e)
  let P := pairRows meet Z X
  let M := pairRows meet Z U
  have x : read X = (natural s,natural c,natural c) := by simp [read,X,barrierRow,barrier,ij,ik]
  have z : read Z = (natural e,natural e,natural s) := by simp [read,Z,barrierRow,barrier,ik.symm,kj]
  have u : read U = (natural t,natural e,natural e) := by simp [read,U,neighborRow,ij,ik]
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  have meetCap (A V : Row n m) (a : pairRows join A V=A) (b : pairRows join V A=V) :
      2*S.price (pairRows meet A V) ≤ S.price A+S.price V := by
    have h := T.uncross A V
    rw [a,b] at h
    omega
  have first (r : Fin 3) (v : Terminal n m) (V : Row n m) : pairRows join (barrierRow s v r) V = barrierRow s v r := by
    funext h; by_cases eq : r=h <;> simp [pairRows,barrierRow,barrier,eq,natural_join]
  have za := meetCap Z X (first ..) (first ..)
  have zu := meetCap Z U (first ..) (by funext h; by_cases eq : i=h <;> simp [U,pairRows,neighborRow,eq,natural_join])
  change 2*S.price P ≤ S.price Z + S.price X at za
  change 2*S.price M ≤ S.price Z + S.price U at zu
  have px : S.price X = -2 := pi
  have pz : S.price Z = -2 := pk
  have upper := strongPair_at_ports S hn hm dual T i j k ij ik kj.symm P M
  change jointLower s (read P) (read M) ≤ 2*(S.price P + S.price M) at upper
  have lower : -2 ≤ jointLower s (read P) (read M) := by
    change -2 ≤ jointLower s (pair meet (read Z) (read X)) (pair meet (read Z) (read U))
    rw [x,z,u]
    exact transport_check s c t e sc st se et
  change 4 ≤ S.price U
  omega

/-- A nonshared exact receiver witness cannot repeat the inactive near
nomination other than the receiver's root. -/
theorem SingleArm.abb_receiver_deficit_ne_two (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i k h l : Fin 3) (ik : i≠k) (lh : l≠h) (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (c e : Terminal n m) (sc : dist s c=2) (se : dist s e=1) (st : dist s t=1) (et : e≠t)
    (pi : S.price (barrierRow s c i) = -2) (pk : S.price (barrierRow s e k) = -2)
    (far : T.price (barrierRow t e l) = -2) (F : Stock B.G) (feas : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (spare : ∀ p, p≠i → load F (D.arm (port p)) < B.c (D.arm (port p))) :
    T.deficit F (barrierRow t e l) ≠ 2 := by
  intro tight
  have upper := S.neighbor_transport T i h l lh across back (natural e) far F feas sat tight spare (natural t)
  rw [natural_self,natural_distance,natural_distance,se] at upper
  have d : dist e t = 2 := by
    cases s <;> cases e <;> cases t <;> simp only [dist] at se st ⊢ <;> split_ifs at * <;> simp_all
  rw [d] at upper
  have lower := S.abb_neighbor_transport_floor hn hm dual i k ik c e t sc se st et pi pk
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
