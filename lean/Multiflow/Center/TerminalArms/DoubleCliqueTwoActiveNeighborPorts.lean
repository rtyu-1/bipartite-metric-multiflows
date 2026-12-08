import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighborColor

/-! Nonshared ports at a receiver of a two-active corner. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

theorem NaturalArmWitnesses.root_distance_cases (V : NaturalArmWitnesses T) (l : Fin 3) :
    dist t (V.root l)=1 ∨ dist t (V.root l)=2 := by
  have lower := V.table.barrier_distance l (natural (V.root l)) rfl
  rw [siteDist_symm,natural_distance] at lower
  have all (a b : Terminal n m) : dist a b≤2 := by
    cases a <;> cases b <;> simp [dist] <;> split <;> decide
  have bound := all t (V.root l)
  omega

/-- If the receiver has opposite color, at least one of its two other
ports is active. Two inactive ports would both nominate s. -/
theorem NaturalArmWitnesses.two_active_receiver_other_active (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h p q : Fin 3)
    (ij : i≠j) (ph : p≠h) (qh : q≠h) (pq : p≠q)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) (cross : dist s t=1) :
    dist t (V.root p)=2 ∨ dist t (V.root q)=2 := by
  rcases V.root_distance_cases p with op|ap
  · rcases V.root_distance_cases q with oq|aq
    · have ep := W.two_active_neighbor_nomination V hn hm dual i j h p ij ph ai aj across back cross op
      have eq := W.two_active_neighbor_nomination V hn hm dual i j h q ij qh ai aj across back cross oq
      exact (V.table.distinct_opposite p q pq op rfl (by rw [ep,eq])).elim
    · exact Or.inr aq
  · exact Or.inl ap

end Karzanov.DoubleClique
