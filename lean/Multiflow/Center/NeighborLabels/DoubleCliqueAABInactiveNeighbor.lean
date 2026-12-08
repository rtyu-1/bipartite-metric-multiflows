import Multiflow.Center.NeighborLabels.DoubleCliqueAABInactiveEdge
import Multiflow.Center.Matchings.DoubleCliquePhysicalActiveEdge
import Multiflow.Center.TerminalArms.DoubleCliqueSharedWitnessTransport

/-! The unused port at an AAB site, when it meets a single-arm
neighbor, leads to the unused port of an opposite-bank AAB site. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private root_colors from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

theorem NaturalArmWitnesses.inactive_back (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) (k h : Fin 3)
    (inactive : dist s (W.root k)=1) (across : D.neighbor (port k)=w) (back : E.neighbor (port h)=v) :
    dist t (V.root h)=1 := by
  apply (V.root_distance_cases h).resolve_right
  intro active
  obtain ⟨ts,_,eq⟩ := V.active_reciprocity W hn hm dual h k active back across
  rw [eq] at inactive
  have sym : dist t s=dist s t := by exact_mod_cast NeighborBounds.sym t s
  omega

/-- Both nonshared ports of this opposite-bank receiver are active.
Its unique inactive port points back along the same ordinary edge. -/
theorem NaturalArmWitnesses.aab_inactive_neighbor (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2) (bk : dist s (W.root k)=1)
    (across : D.neighbor (port k)=w) (back : E.neighbor (port h)=v) :
    dist s t=1 ∧ dist t (V.root h)=1 ∧ ∀ l, l≠h → dist t (V.root l)=2 := by
  have ty := W.inactive_back V hn hm dual k h bk across back
  have names := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price _) (W.price _)
  have pj : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [names] using W.price j
  obtain ⟨F,valid,sat,caps⟩ := S.two_active_corner_stock hn hm dual (W.root i) ai i j k ij ik jk (W.price _) pj
  have empty : load F (E.arm (port h)) ≤ 0 := by
    rw [← T.shared_arm_eq k h across back]; simpa using caps k
  have spare (l) (lk : l≠k) : load F (D.arm (port l)) < B.c (D.arm (port l)) := by
    have bound := caps l
    rw [if_neg lk] at bound
    rw [B.one,Nat.cast_one]; linarith only [bound]
  have tight := T.zero_port_deficit_exact F valid sat h empty h (V.root h) ty (V.price h)
  have diff : t≠s := by
    intro eq
    subst t
    have up := S.shared_neighbor_transport T k h across back (natural (V.root h)) (V.price h) F valid sat tight spare (natural (V.root h))
    rw [natural_self,natural_distance,ty,natural_self] at up
    have lower := S.two_active_inactive_floor hn hm dual i j k ij ik jk (W.root i) (V.root h) ai ty (W.price _) pj
    omega
  have st := (root_colors s t diff).resolve_right (fun same =>
    S.shared_opposite_deficit_ne_two T hn hm dual k h across back _ same ty (V.price h) F valid sat spare tight)
  refine ⟨st,ty,fun l lh => (V.root_distance_cases l).resolve_left ?_⟩
  intro opp
  exact S.aab_inactive_nonshared T hn hm dual i j k h l ij ik jk lh across back
    _ _ ai st opp (W.price i) pj (V.price l)

end Karzanov.DoubleClique
