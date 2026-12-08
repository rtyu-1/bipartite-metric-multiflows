import Multiflow.Center.NeighborLabels.DoubleCliqueAAAReciprocity
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborPorts
import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighbor
import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborRoot
import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborSameBank
import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborDeficit

/-! Active edges from an AAA or AAB site to a single-arm neighbor. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private other_bank from Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

private theorem far_distances (s t b d : Terminal n m) (st : dist s t=1) (sb : dist s b=1)
    (td : dist t d=2) (bt : b≠t) (bd : b≠d) : dist t b=2 ∧ dist b d=2 := by
  cases s <;> cases t <;> cases b <;> cases d <;>
    simp only [dist] at * <;> split_ifs at * <;> simp_all

/-- Opposite true arms cannot share an active edge from an AAB source.
All sharp physical rows in each comparison are evaluated on one stock. -/
theorem NaturalArmWitnesses.aab_neighbor_not_opposite (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j k h : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2) (ak : dist s (W.root k)=1)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : dist s t≠1 := by
  intro cross
  let b := W.root k
  let c := W.root i
  have sc : dist s c=2 := ai
  have sb : dist s b=1 := ak
  have pi : S.price (barrierRow s c i) = -2 := W.price i
  have names := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price _) (W.price _)
  have pj : S.price (barrierRow s c j) = -2 := by simpa only [c,names] using W.price j
  have pk : S.price (barrierRow s b k) = -2 := W.price k
  obtain ⟨F,valid,sat,caps,half,ends⟩ := S.two_active_receiver T hn hm dual
    i j k h ij ik jk across back c sc pi pj
  have spare (u) (_ : u≠i) : load F (D.arm (port u)) < B.c (D.arm (port u)) := by
    rw [B.one,Nat.cast_one]; linarith only [caps u]
  obtain ⟨h1,h2,h12⟩ := (by decide +kernel : ∀ h : Fin 3, h+1≠h ∧ h+2≠h ∧ h+1≠h+2) h
  obtain ⟨p,q,ph,qh,pq,active⟩ : ∃ p q : Fin 3, p≠h ∧ q≠h ∧ p≠q ∧ dist t (V.root p)=2 := by
    rcases W.two_active_receiver_other_active V hn hm dual i j h (h+1) (h+2) ij h1 h2 h12
      ai aj across back cross with a | a
    · exact ⟨_,_,h1,h2,h12,a⟩
    · exact ⟨_,_,h2,h1,h12.symm,a⟩
  let d := V.root p
  have sharp : T.price (barrierRow t d p) = -2 := V.price p
  have upper := T.two_active_neighbor_deficit_sum V F valid sat h p q ph.symm qh.symm pq s c sc cross half ends
  have low (l) : 2 ≤ T.deficit F (barrierRow t (V.root l) l) := by
    have lo := (T.deficit_bound F (barrierRow t (V.root l) l) valid sat).1
    simpa only [V.price l,Int.cast_neg,Int.cast_ofNat,neg_neg] using lo
  have dp : T.deficit F (barrierRow t d p)=2 := by dsimp [d]; linarith only [upper,low p,low q]
  have dq : T.deficit F (barrierRow t (V.root q) q)=2 := by linarith only [upper,low p,low q]
  by_cases bt : b=t
  · have pk' : S.price (barrierRow s t k) = -2 := bt ▸ pk
    exact S.aab_root_receiver_deficit_ne_two T hn hm dual i j k h p ij ik jk ph across back
      c d sc cross active pi pj pk' sharp F valid sat spare dp
  by_cases bd : b=d
  · have td : dist t b=2 := bd.symm ▸ active
    have tb := (other_bank s t b cross td).2
    have f := S.aab_repeated_far_floor hn hm dual i j k ij ik jk c b t sc sb cross bt pi pj pk
    have paid := S.neighbor_transport T i h p ph across back (natural d) sharp F valid sat dp spare (natural t)
    rw [← bd,natural_self,natural_distance,natural_distance,sb,tb] at paid
    omega
  have aq : dist t (V.root q)=2 := by
    rcases V.root_distance_cases q with op|a
    · exact (bt (S.aab_receiver_opposite_eq T hn hm dual i j k h q ij ik jk qh across back
        c b _ sc sb cross op pi pj pk (V.price q) F valid sat dq spare)).elim
    · exact a
  have eq := T.same_side_nominees_eq (by omega) (by omega) dual q p pq.symm _ _ aq active (V.price _) (V.price _)
  have arms := S.aab_receiver_arm_ends T F valid sat caps i j k ij ik jk across b sb cross bt pk
  obtain ⟨tb,bd'⟩ := far_distances s t b d cross sb active bt bd
  have paid := T.aab_neighbor_double_fresh F valid sat h p q ph.symm qh.symm pq
    s c b d sc cross tb active bd' half ends arms
  change V.root q = d at eq
  rw [eq] at dq
  linarith only [paid,dp,dq]

/-- Every active edge out of an AAA or AAB source that meets another
single-arm vertex is active in reverse, and both nominations give the
other site's actual terminal root. -/
theorem NaturalArmWitnesses.two_active_reciprocity (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h : Fin 3) (ij : i≠j)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) :
    W.root i=t ∧ V.root h=s := by
  apply W.two_active_same_bank_reciprocity V hn hm dual i j h ij ai aj across back
  obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ij
  rcases W.root_distance_cases k with op|ak
  · exact W.aab_neighbor_not_opposite V hn hm dual i j k h ij ik jk ai aj op across back
  · have labels (l : Fin 3) : W.root l = W.root i := by
      rcases (by decide +kernel : ∀ i j k : Fin 3, i≠j → i≠k → j≠k → ∀ l, l=i ∨ l=j ∨ l=k)
        i j k ij ik jk l with rfl|rfl|rfl
      · rfl
      · exact S.same_side_nominees_eq (by omega) (by omega) dual _ _ ij.symm _ _ aj ai (W.price _) (W.price _)
      · exact S.same_side_nominees_eq (by omega) (by omega) dual _ _ ik.symm _ _ ak ai (W.price _) (W.price _)
    exact W.aaa_neighbor_not_opposite V hn hm dual _ ai labels i h across back

end Karzanov.DoubleClique
