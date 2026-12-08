import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighborColor
import Multiflow.Center.NeighborLabels.DoubleCliqueReciprocalReceiver

/-! The actual roots and the two split nominations on a shared edge.
The two-active result applies to AAA and AAB sources. For AAA the
receiver's bank is determined by the edge itself. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- The two ends of an active edge nominate each other's actual roots
when the source has two active ports and the receiver is on the same bank. -/
theorem NaturalArmWitnesses.two_active_same_bank_reciprocity (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h : Fin 3) (ij : i≠j)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (bank : dist s t≠1) : W.root i=t ∧ V.root h=s := by
  have root := W.two_active_neighbor_root V hn hm dual i j h ij ai aj across back bank
  exact ⟨root.symm,W.two_active_reciprocal V hn hm dual i j h ij ai aj across back root⟩

/-- At every port of an AAA star, any single-arm neighbor has actual
root c and nominates the source root s back along the same physical edge. -/
theorem NaturalArmWitnesses.aaa_reciprocity (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m)
    (sc : dist s c=2) (aaa : ∀ l, W.root l=c) (i h : Fin 3)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : t=c ∧ V.root h=s := by
  have other : i≠i+1 := by fin_cases i <;> decide
  have active (l : Fin 3) : dist s (W.root l)=2 := by rw [aaa,sc]
  have bank := W.aaa_neighbor_not_opposite V hn hm dual c sc aaa i h across back
  obtain ⟨left,right⟩ := W.two_active_same_bank_reciprocity V hn hm dual i (i+1) h other
    (active _) (active _) across back bank
  exact ⟨left.symm.trans (aaa i),right⟩

end Karzanov.DoubleClique
