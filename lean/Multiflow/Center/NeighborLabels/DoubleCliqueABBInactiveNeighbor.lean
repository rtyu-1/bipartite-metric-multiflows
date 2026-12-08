import Multiflow.Center.NeighborLabels.DoubleCliqueAABInactiveNeighbor
import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveDoubleImpossible
import Multiflow.Center.NeighborLabels.DoubleCliqueInactiveSingleReceiver

/-! The inactive ports of an ABB star meet opposite-bank ABB stars,
with the four actual root names propagated across the physical edge. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.CenterSplit Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private root_colors from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

private theorem apart {s b d : Terminal n m} (sb : dist s b=1) (sd : dist s d=1) (bd : b≠d) : dist b d=2 := by
  cases s <;> cases b <;> cases d <;> simp only [dist] at sb sd ⊢ <;> split_ifs at * <;> simp_all

private theorem active_exists (V : NaturalArmWitnesses T) : ∃ p, dist t (V.root p)=2 := by
  cases V.pattern with
  | aaa c a names => exact ⟨0, names 0 ▸ a⟩
  | aab c b k a _ _ names =>
    have ne := (by decide +kernel : ∀ k : Fin 3, k+1≠k) k
    exact ⟨k+1, names _ ne ▸ a⟩
  | abb c b d p a _ _ _ name _ _ => exact ⟨p,name ▸ a⟩

/-- Looking from the source along the port nominating b, the receiver
has true root d (the other inactive nomination) and points back to the
active companion c. Its two remaining ports have opposite activities. -/
theorem NaturalArmWitnesses.abb_inactive_direction (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : dist s (W.root i)=2) (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1)
    (across : D.neighbor (port j)=w) (back : E.neighbor (port h)=v) :
    t=W.root k ∧ V.root h=W.root i ∧
      ∃ p q : Fin 3, h≠p ∧ h≠q ∧ p≠q ∧ dist t (V.root p)=2 ∧ dist t (V.root q)=1 := by
  have inactive := W.inactive_back V hn hm dual j h bj across back
  obtain ⟨p,active⟩ := active_exists V
  have hp : h≠p := fun eq => by rw [←eq,inactive] at active; contradiction
  obtain ⟨q,hq,pq⟩ := (by decide +kernel : ∀ h p : Fin 3, h≠p → ∃ q, h≠q ∧ p≠q) h p hp
  have other := (V.root_distance_cases q).resolve_right (fun aq => by
    have all := (V.aab_inactive_neighbor W hn hm dual p q h j pq hp.symm hq.symm active aq inactive back across).2.2
    have bad := all k jk.symm
    omega)
  have bd : dist (W.root j) (W.root k)=2 :=
    apart bj dk (fun eq => W.table.distinct_opposite j k jk bj rfl (by rw [eq]))
  have slot_eq (z : Fin 3) : slot (ordinaryPort z)=port z := by fin_cases z <;> rfl
  have shared := (T.shared_arm_eq j h across back).symm
  obtain ⟨F,valid,sat,caps,_,first,second,ends⟩ := W.abb_inactive_receiver (E:=E) hn hm dual i j k (ordinaryPort h)
    ij ik jk across (by simpa only [ports,slot_eq] using back) (by simpa only [ports,slot_eq] using shared) ci bj dk
  have quarters : InactiveQuarters F ((ports E).edge (ordinaryPort h)) s := ⟨first,second⟩
  have classified := T.inactive_receiver_quarters V F valid sat h p q hp hq pq
    s _ _ _ ci bj dk bd inactive active quarters ends
  have spare (l) (_ : l≠j) : load F (D.arm (port l)) < B.c (D.arm (port l)) := by
    rw [B.one,Nat.cast_one]; linarith only [caps l]
  have cross := (root_colors s t classified.1).resolve_right (fun same =>
    S.shared_opposite_deficit_ne_two T hn hm dual j h across back _ same inactive
      (V.price h) F valid sat spare (classified.2.2.1 same).2)
  obtain ⟨root,nom,_⟩ := T.inactive_opposite_root V F valid sat h p q hp hq pq
    s _ _ _ ci bj dk bd cross inactive active quarters ends
  exact ⟨root,nom,p,q,hp,hq,pq,active,other⟩

/-- The near and far active companions and both pairs of inactive
nominations are all identified by applying the two directed statements. -/
theorem NaturalArmWitnesses.abb_inactive_reciprocity (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : dist s (W.root i)=2) (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1)
    (across : D.neighbor (port j)=w) (back : E.neighbor (port h)=v) :
    t=W.root k ∧ V.root h=W.root i ∧ ∃ p q : Fin 3, h≠p ∧ h≠q ∧ p≠q ∧
      dist t (V.root p)=2 ∧ dist t (V.root q)=1 ∧ V.root p=W.root j ∧ V.root q=s := by
  obtain ⟨root,nom,p,q,hp,hq,pq,ap,oq⟩ := W.abb_inactive_direction V hn hm dual i j k h ij ik jk ci bj dk across back
  have oh := W.inactive_back V hn hm dual j h bj across back
  obtain ⟨root',nom',_⟩ := V.abb_inactive_direction W hn hm dual p h q j hp.symm pq hq ap oh oq back across
  exact ⟨root,nom,p,q,hp,hq,pq,ap,oq,nom'.symm,root'.symm⟩

end Karzanov.DoubleClique
