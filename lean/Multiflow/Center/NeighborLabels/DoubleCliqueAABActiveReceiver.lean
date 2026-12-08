import Multiflow.Center.NeighborLabels.DoubleCliqueAABActiveReceiverFloor
import Multiflow.Center.NeighborLabels.DoubleCliqueAABActiveReceiverPrice
import Multiflow.Center.Configuration.DoubleCliqueNoAABAtlas
import Multiflow.Center.Matchings.DoubleCliquePhysicalActiveEdge

/-! An active edge issuing from a star with an inactive port reaches
a receiver whose only active port is that same edge. Applying the
restriction in both directions excludes an AAB star. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- If the source has an inactive port away from the shared active
edge, each nonshared port of the receiver has an opposite-bank nomination. -/
theorem NaturalArmWitnesses.only_active_at_receiver (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i k h : Fin 3) (ik : i≠k) (ai : dist s (W.root i)=2) (bk : dist s (W.root k)=1)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) :
    ∀ p, p≠h → dist t (V.root p)=1 := by
  obtain ⟨st,_,shared⟩ := W.active_reciprocity V hn hm dual i h ai across back
  have ts : dist t s=2 := by
    have sym : dist t s=dist s t := by exact_mod_cast NeighborBounds.sym t s
    exact sym.trans st
  have ah : dist t (V.root h)=2 := by rw [shared,ts]
  have tb : dist t (W.root k)=1 := by
    generalize W.root k=b at bk ⊢
    cases s <;> cases t <;> cases b <;> simp only [dist] at st bk ⊢ <;> (try split_ifs at st bk) <;> omega
  intro p ph
  apply (V.root_distance_cases p).resolve_right
  intro ap
  obtain ⟨q,hq,pq⟩ := (by decide +kernel : ∀ h p : Fin 3, ∃ q, h≠q ∧ p≠q) h p
  have nom := T.same_side_nominees_eq (by omega) (by omega) dual p h ph _ _ ap ah (V.price p) (V.price h)
  have rowH : T.price (barrierRow t s h) = -2 := by simpa only [shared] using V.price h
  have rowP : T.price (barrierRow t s p) = -2 := by simpa only [nom,shared] using V.price p
  obtain ⟨U,atH,upper⟩ := S.aab_active_receiver_price T i k h p q ik ph.symm hq pq across back _ st bk (W.price k)
  exact (not_le_of_gt (T.aab_active_receiver_floor hn hm dual s _ ts tb h p q ph.symm hq pq rowH rowP U atH)) upper

/-- Every active port of a source with an inactive port physically
reaches a single-arm ABB vertex, with its unique active port pointing back. -/
theorem NaturalArmWitnesses.physical_active_edge_of_inactive (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i k : Fin 3) (ik : i≠k) (ai : dist s (W.root i)=2) (bk : dist s (W.root k)=1) :
    ∃ (E : FourFork B.G B.c (D.neighbor (port i))) (T : SingleArm E (W.root i)),
      E.neighbor (port 1)=v ∧ E.arm (port 1)=D.arm (port i) ∧
        ∀ V : NaturalArmWitnesses T, V.root 1=s ∧ ∀ p, p≠1 → dist (W.root i) (V.root p)=1 := by
  obtain ⟨E,T,back,edge,names⟩ := W.physical_active_edge hn hm dual i ai
  exact ⟨E,T,back,edge,fun V =>
    ⟨names V,W.only_active_at_receiver V hn hm dual i k 1 ik ai bk rfl back⟩⟩

/-- Taking an active edge at an AAB source first forces an ABB receiver.
The same restriction in reverse forces both other source ports inactive. -/
theorem Island.CenterCase.noAAB (B : CenterCase n m centerOrigin) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) : NoAAB B := by
  intro v D s S W two
  obtain ⟨k,bk,others⟩ := W.active_count_two_iff.mp two
  obtain ⟨i,j,ik,jk,ji⟩ := (by decide +kernel : ∀ k : Fin 3, ∃ i j, i≠k ∧ j≠k ∧ j≠i) k
  have ai := others i ik
  obtain ⟨E,T,back,_,names⟩ := W.physical_active_edge_of_inactive hn hm dual i k ik ai bk
  obtain ⟨V⟩ := naturalArmWitnesses_nonempty T hn hm dual
  obtain ⟨atH,far⟩ := names V
  have ah : dist (W.root i) (V.root 1)=2 := by
    rw [atH]
    have sym : dist (W.root i) s=dist s (W.root i) := by exact_mod_cast NeighborBounds.sym _ _
    exact sym.trans ai
  have excl := V.only_active_at_receiver W hn hm dual 1 0 i (by decide) ah (far 0 (by decide)) back rfl j ji
  exact (by decide : (2:ℕ)≠1) ((others j jk).symm.trans excl)

end Karzanov.DoubleClique
