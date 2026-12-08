import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerStock

/-! A deleted port forces every sharp opposite-bank row at the receiving
star to attain its exterior deficit. Two sharp barriers at the source
exclude any such row away from the shared port of an opposite receiver. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit Finset JointCheck
open private another both_checks from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
open private slot_ordinary from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

private theorem exact_of_star (T : SingleArm E t) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (U : Row n m) (sharp : T.price U = -2)
    (z : Site n m) (cap : loadedStar (D := E) (s := t) F U z ≤ 2) : T.deficit F U = 2 := by
  have bound := T.loaded_star F valid sat U z
  have p : (T.price U : ℝ) = -2 := by rw [sharp]; norm_num
  obtain ⟨_,flat⟩ := bound.2 (by linarith only [bound.1,p,cap])
  have eq := (T.deficit_bound F U valid sat).2.mpr (by
    intro e off spare
    have avoid : ¬ ((B.G.edge e).1 = w ∨ (B.G.edge e).2 = w) := by
      intro atw
      obtain ⟨j,rfl⟩ := E.cover e (by rw [B.one]; decide) atw
      exact off (E.mem_armSet j)
    obtain ⟨a,b⟩ := not_or.mp avoid
    simpa [restoredPin,FourFork.atSite,lengthOf,a,b] using flat e off spare)
  linarith only [eq,p]

private theorem loaded_at_nominee (F : Stock B.G) (t y : Terminal n m) (h : Fin 3) :
    loadedStar (D := E) (s := t) F (barrierRow t y h) (natural y) =
      2*(dist y t : ℝ)*(load F (E.arm (0,false)) + load F (E.arm (port h))) := by
  have self : dist y y = 0 := by cases y <;> simp [dist]
  fin_cases h <;>
    simp [loadedStar,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,fill,barrierRow,barrier,
      port,natural_distance,natural_self,self] <;> ring

/-- With a deleted ordinary port, every sharp row nominating a terminal
on the opposite bank is exact on this same stock. -/
theorem SingleArm.zero_port_deficit_exact (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (h : Fin 3)
    (empty : load F (E.arm (port h)) ≤ 0) (l : Fin 3) (y : Terminal n m)
    (ty : dist t y = 1) (sharp : T.price (barrierRow t y l) = -2) :
    T.deficit F (barrierRow t y l) = 2 := by
  have maxLoad (e) : load F e ≤ 1 := by simpa only [B.one,Nat.cast_one] using valid.2 e
  by_cases eq : l=h
  · subst l
    apply exact_of_star T F valid sat _ sharp (natural y)
    have sym : dist y t = dist t y := by cases y <;> cases t <;> simp [dist,eq_comm]
    rw [loaded_at_nominee,sym,ty]
    push_cast
    linarith only [empty,maxLoad (E.arm (0,false))]
  · obtain ⟨q,lq,hq⟩ := (by decide +kernel : ∀ l h : Fin 3, l≠h → ∃ q, l≠q ∧ h≠q) l h eq
    apply exact_of_star T F valid sat _ sharp (natural t)
    rw [loaded_barrier_star F t y l h q eq lq hq,ty,Nat.cast_one]
    change 2*(1:ℝ)*(load F (E.arm (slot (ordinaryPort h))) + load F (E.arm (slot (ordinaryPort q)))) ≤ 2
    rw [slot_ordinary,slot_ordinary]
    linarith only [empty,maxLoad (E.arm (port q))]

/-- The two retained active barriers alone force a price of at least
four when their two ports are assigned the actual source root. -/
theorem SingleArm.two_active_inactive_floor (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (c z : Terminal n m) (sc : dist s c=2) (sz : dist s z=1)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2) :
    4 ≤ S.price (neighborRow k (natural z) (natural s)) := by
  obtain ⟨d,zd⟩ := another hn hm z
  have h := S.cornerBound_sound hn hm dual c i j k ij ik jk pi pj 2 (neighborRow k (natural z) (natural s))
  apply le_trans _ h
  simpa only [neighborRow,if_neg ik.symm,if_neg jk.symm,if_pos rfl] using
    (both_checks s c z d sc sz zd).1

/-- An opposite single-arm receiver of a deleted two-active port has
no inactive port away from the common edge. -/
theorem SingleArm.aab_inactive_nonshared (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h l : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (lh : l≠h)
    (across : D.neighbor (port k)=w) (back : E.neighbor (port h)=v)
    (c y : Terminal n m) (sc : dist s c=2) (st : dist s t=1) (ty : dist t y=1)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (sharp : T.price (barrierRow t y l) = -2) : False := by
  obtain ⟨F,valid,sat,caps⟩ := S.two_active_corner_stock hn hm dual c sc i j k ij ik jk pi pj
  have empty : load F (E.arm (port h)) ≤ 0 := by
    rw [← T.shared_arm_eq k h across back]
    simpa using caps k
  have tight := T.zero_port_deficit_exact F valid sat h empty l y ty sharp
  have spare (p : Fin 3) (pk : p≠k) : load F (D.arm (port p)) < B.c (D.arm (port p)) := by
    have cap := caps p
    rw [if_neg pk] at cap
    rw [B.one,Nat.cast_one]
    linarith only [cap]
  have same := S.exact_neighbor_nomination T hn hm dual k h l lh across back y st ty sharp F valid sat tight spare
  subst y
  have upper := S.neighbor_transport T k h l lh across back (natural s) sharp F valid sat tight spare (natural t)
  rw [natural_self,natural_self,natural_distance,st] at upper
  have lower := S.two_active_inactive_floor hn hm dual i j k ij ik jk c t sc st pi pj
  omega

end Karzanov.DoubleClique.Island.ExteriorPrice
