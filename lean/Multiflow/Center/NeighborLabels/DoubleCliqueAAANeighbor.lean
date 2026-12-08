import Multiflow.Center.NeighborLabels.DoubleCliqueAdjacentArmTransport
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoCornerRelabel
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerSound

/-! An opposite-color neighbor of an AAA star cannot transport even one
exact nonshared natural witness. The test uses only the far root as the
reinserted site. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck CornerCheck
variable {n m : ℕ}

private def checks (s c t d : Terminal n m) : Prop :=
  4 ≤ cornerBound s c 2 (natural s,natural s,natural t) ∧
  1 ≤ cornerBound s c 3 (pair meet (natural c,natural c,natural s) (natural d,natural d,natural t))

set_option maxHeartbeats 0 in
private theorem compact : checks (n:=2) (m:=2) (.inl 0) (.inl 1) (.inr 0) (.inr 1) := by
  unfold checks
  decide +kernel

private theorem mapped (e : LabelMap n m a b) (s c t d : Terminal n m) :
    checks (e.term s) (e.term c) (e.term t) (e.term d) ↔ checks s c t d := by
  have three (p q r : Terminal n m) : (natural (e.term p),natural (e.term q),natural (e.term r)) =
      e.triple (natural p,natural q,natural r) := by simp [LabelMap.triple,e.root]
  simp only [checks,three,e.triple_meet,mapped_bound]

private def namePair {n : ℕ} (a b : Fin n) (ab : a≠b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i=0 then a else b,by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

private theorem left_checks (s c : Fin n) (t d : Fin m) (sc : s≠c) (td : t≠d) :
    checks (.inl s) (.inl c) (.inr t) (.inr d) := by
  let e := LabelMap.rename (namePair s c sc) (namePair t d td)
  exact (mapped e (.inl 0) (.inl 1) (.inr 0) (.inr 1)).mpr compact

private theorem both_checks (s c t d : Terminal n m) (sc : dist s c=2) (st : dist s t=1) (td : dist t d=2) :
    checks s c t d := by
  have impossible {l} (u v : Fin l) : (if u=v then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases c <;> cases t <;> cases d <;>
    first | (solve | simp [dist] at sc) | (solve | simp [dist,impossible] at st) | (solve | simp [dist] at td) | skip
  case inl.inl.inr.inr s c t d =>
    exact left_checks s c t d (fun h => by simp [dist,h] at sc) (fun h => by simp [dist,h] at td)
  case inr.inr.inl.inl s c t d =>
    exact (mapped LabelMap.swap (.inl s) (.inl c) (.inr t) (.inr d)).mpr
      (left_checks s c t d (fun h => by simp [dist,h] at sc) (fun h => by simp [dist,h] at td))

private theorem another (hn : 3≤n) (hm : 3≤m) (t : Terminal n m) : ∃ d, dist t d=2 := by
  have alt {l} (hl : 3≤l) (a : Fin l) : ∃ b : Fin l, a≠b := by
    let u : Fin l := ⟨0,by omega⟩
    let v : Fin l := ⟨1,by omega⟩
    by_cases h : a=u
    · exact ⟨v,h ▸ (fun eq => Nat.zero_ne_one (congrArg Fin.val eq) : u≠v)⟩
    · exact ⟨u,h⟩
  cases t with
  | inl t => obtain ⟨d,ne⟩ := alt hn t; exact ⟨.inl d,by simp [dist,ne]⟩
  | inr t => obtain ⟨d,ne⟩ := alt hm t; exact ⟨.inr d,by simp [dist,ne]⟩

open private natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} {D : FourFork B.G B.c v} {E : FourFork B.G B.c w}
  {s t : Terminal n m}

/-- A nonpositive transported price contradicts the AAA witnesses. If the
repeated label is the near root, two uncrossings already give price at
least four. For a far-bank label, the meet costs at least one. -/
theorem SingleArm.aaa_neighbor_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m) (sc : dist s c=2)
    (price : ∀ i, S.price (barrierRow s c i) = -2) (i : Fin 3) (a : Terminal n m)
    (st : dist s t=1) (bank : a=s ∨ dist t a=2) :
    0 < S.price (neighborRow i (natural t) (natural a)) := by
  let j := i+1
  let k := i+2
  obtain ⟨jk,ji,ki⟩ := (by decide +kernel : ∀ i : Fin 3, i+1≠i+2 ∧ i+1≠i ∧ i+2≠i) i
  let read (Z : Row n m) : Triple n m := (Z j,Z k,Z i)
  have bound (l) (Z : Row n m) : cornerBound s c l (read Z) ≤ S.price Z :=
    S.cornerBound_sound hn hm dual c j k i jk ji ki (price j) (price k) l Z
  let U := neighborRow i (natural t) (natural a)
  have u : read U = (natural a,natural a,natural t) := by simp [read,U,neighborRow,j,k,ji.symm,ki.symm]
  change 0 < S.price U
  rcases bank with rfl | ta
  · obtain ⟨d,td⟩ := another hn hm t
    have h := bound 2 U
    rw [u] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : (0:ℤ)<4) (both_checks _ _ _ _ sc st td).1) h
  · let R := barrierRow s c i
    let M := pairRows meet R U
    have r : read R = (natural c,natural c,natural s) := by simp [read,R,barrierRow,barrier,j,k,ji.symm,ki.symm]
    have m : read M = pair meet (read R) (read U) := rfl
    have h := bound 3 M
    rw [m,r,u] at h
    have low := (both_checks _ _ _ _ sc st ta).2.trans h
    have ru : pairRows join R U = R := by
      funext p; by_cases e : i=p <;> simp [R,U,pairRows,barrierRow,barrier,neighborRow,e,natural_join]
    have ur : pairRows join U R = U := by
      funext p; by_cases e : i=p <;> simp [R,U,pairRows,barrierRow,barrier,neighborRow,e,natural_join]
    obtain ⟨_,_,_,T,_⟩ := S.finite_table dual
    have f := T.uncross R U
    rw [ru,ur,show S.price R = -2 from price i] at f
    change 2*S.price M + -2 + S.price U ≤ 2*(-2 + S.price U) at f
    omega

private theorem other_bank (s t a : Terminal n m) (st : dist s t=1) (ta : dist t a=2) :
    dist s a=1 ∧ dist a t=2 := by
  cases s <;> cases t <;> cases a <;> simp only [dist] at * <;> split_ifs at * <;> simp_all

private theorem root_colors (t a : Terminal n m) (off : a≠t) : dist t a=1 ∨ dist t a=2 := by
  cases t <;> cases a <;> simp_all [dist,eq_comm]

/-- No nonshared natural witness of the opposite arm has exact deficit
on a saturated stock whose two nonshared edges at the AAA arm are slack. -/
theorem SingleArm.aaa_receiver_deficit_ne_two (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (c : Terminal n m) (sc : dist s c=2) (price : ∀ h, S.price (barrierRow s c h) = -2)
    (i k j : Fin 3) (jk : j≠k) (across : D.neighbor (port i)=w) (back : E.neighbor (port k)=v)
    (a : Terminal n m) (st : dist s t=1) (off : a≠t) (sharp : T.price (barrierRow t a j) = -2)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (spare : ∀ h, h ≠ i → load F (D.arm (port h)) < B.c (D.arm (port h))) :
    T.deficit F (barrierRow t a j) ≠ 2 := by
  intro tight
  have upper := S.neighbor_transport T i k j jk across back (natural a) sharp F feas sat tight spare (natural t)
  rw [natural_self,natural_distance,natural_distance] at upper
  rcases root_colors t a off with op | ta
  · have eq := S.exact_neighbor_nomination T hn hm dual i k j jk across back a st op sharp F feas sat tight spare
    subst a
    have lower := S.aaa_neighbor_floor hn hm dual c sc price i s st (Or.inl rfl)
    have zero := natural_distance s s
    rw [natural_self] at zero
    omega
  · obtain ⟨sa,at'⟩ := other_bank s t a st ta
    have lower := S.aaa_neighbor_floor hn hm dual c sc price i a st (Or.inr ta)
    omega

end Karzanov.DoubleClique.Island.ExteriorPrice
