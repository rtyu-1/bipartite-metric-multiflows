import Multiflow.Center.NeighborLabels.DoubleCliqueABBNeighborDeficit
import Multiflow.Center.NeighborLabels.DoubleCliqueABBNeighborTransport
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReciprocity

/-! An active edge of an ABB star cannot meet an opposite-bank or
identically rooted single-arm star. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private root_colors from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
open private far_distances from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReciprocity
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- The two exact nonshared deficits rule out an opposite arm. One of
its nominations would have to be the other actual terminal on its arm;
transport from that exact row contradicts the corresponding near witness. -/
theorem NaturalArmWitnesses.abb_neighbor_not_opposite (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k h : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (ai : dist s (W.root i)=2)
    (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : dist s t≠1 := by
  intro st
  obtain ⟨F,valid,sat,caps,half,ends⟩ := W.abb_receiver T hn hm dual i j k h ij ik jk across back bj dk
  have spare (u) (_ : u≠i) : load F (D.arm (port u)) < B.c (D.arm (port u)) := by
    rw [B.one,Nat.cast_one]; linarith only [caps u]
  have distinct : W.root j ≠ W.root k := fun eq => W.table.distinct_opposite j k jk bj rfl (by rw [eq])
  obtain ⟨u,iu,su,ut,arm⟩ : ∃ u : Fin 3, i≠u ∧ dist s (W.root u)=1 ∧ W.root u≠t ∧
      ReceivingArmEnds E F t (W.root u) := by
    rcases ends.receiver_root_cases T valid sat st with tj|tk
    · exact ⟨k,ik,dk,fun e => distinct (tj.symm.trans e.symm),
        ends.arm_partner sat st distinct _ (.inl ⟨tj,rfl⟩)⟩
    · exact ⟨j,ij,bj,fun e => distinct (e.trans tk),
        ends.arm_partner sat st distinct _ (.inr ⟨tk,rfl⟩)⟩
  obtain ⟨h1,h2,h12⟩ := (by decide +kernel : ∀ h : Fin 3, h+1≠h ∧ h+2≠h ∧ h+1≠h+2) h
  have choose (p q : Fin 3) (ph : p≠h) (qh : q≠h) (pq : p≠q) (ap : dist t (V.root p)=2) : False := by
    obtain ⟨dp,dq⟩ := T.abb_neighbor_exact V F valid sat h p q ph.symm qh.symm pq
      s _ _ st half ends
    by_cases eq : W.root u = V.root p
    · rw [← eq] at dp
      exact S.abb_receiver_deficit_ne_two T hn hm dual i u h p iu ph across back _ _ ai su st ut
        (W.price i) (W.price u) (by simpa only [eq] using V.price p) F valid sat spare dp
    obtain ⟨tb,bd⟩ := far_distances s t (W.root u) (V.root p) st su ap ut eq
    rcases V.root_distance_cases q with opp|active
    · have up := T.abb_neighbor_mixed_fresh F valid sat h p q ph.symm qh.symm pq
        s _ _ (W.root u) (V.root p) (V.root q) st tb ap bd opp half ends arm
      linarith only [up,dp,dq]
    · have names := T.same_side_nominees_eq (by omega) (by omega) dual q p pq.symm _ _ active ap (V.price _) (V.price _)
      rw [names] at dq
      have up := T.abb_neighbor_double_fresh F valid sat h p q ph.symm qh.symm pq
        s _ _ (W.root u) (V.root p) st tb ap bd half ends arm
      linarith only [up,dp,dq]
  rcases V.root_distance_cases (h+1) with op|ap
  · rcases V.root_distance_cases (h+2) with oq|aq
    · obtain ⟨dp,dq⟩ := T.abb_neighbor_exact V F valid sat h (h+1) (h+2) h1.symm h2.symm h12 s _ _ st half ends
      have contra := S.opposite_neighbor_deficit_gt_four T V hn hm dual i h (h+1) (h+2)
        h1 h2 h12 across back st op oq F valid sat spare
      linarith only [contra,dp,dq]
    · exact choose _ _ h2 h1 h12.symm aq
  · exact choose _ _ h1 h2 h12 ap

/-- All three split profiles thus have distinct same-bank true arms
across an active edge, whenever both actual stars have a single arm. -/
theorem NaturalArmWitnesses.abb_neighbor_distance (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k h : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (ai : dist s (W.root i)=2)
    (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : dist s t=2 := by
  have bank := W.abb_neighbor_not_opposite V hn hm dual i j k h ij ik jk ai bj dk across back
  have diff : t≠s := by
    intro eq
    subst t
    obtain ⟨F,valid,sat,_,half,ends⟩ := W.abb_receiver T hn hm dual i j k h ij ik jk across back bj dk
    obtain ⟨h1,h2,h12⟩ := (by decide +kernel : ∀ h : Fin 3, h≠h+1 ∧ h≠h+2 ∧ h+1≠h+2) h
    have upper := T.rooted_same_root_deficit_sum V F valid sat h (h+1) (h+2) h1 h2 h12
      ⟨W.root i,ai⟩ half (fun a mem pos l r turn =>
        let e := ends a mem pos l r turn
        ⟨e.sharedIn,e.sharedOut,e.armIn,e.armOut⟩)
    have low (a) : 2 ≤ T.deficit F (barrierRow s (V.root a) a) := by
      have lo := (T.deficit_bound F (barrierRow s (V.root a) a) valid sat).1
      simpa [V.price a] using lo
    linarith only [low (h+1),low (h+2),upper]
  exact (root_colors s t diff).resolve_left bank

end Karzanov.DoubleClique
