import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveNeighbor
import Multiflow.Center.TerminalArms.DoubleCliqueActiveNeighborInventory

/-! Physical receivers of inactive ports in the two single-arm patterns
that contain such ports. The shared ordinary edge occupies far port 1. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- An inactive ABB port always meets another ABB star. Its remaining
inactive nomination and active nomination identify the four actual
terminal names across the same physical edge. -/
theorem NaturalArmWitnesses.physical_abb_inactive_edge (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : dist s (W.root i)=2) (bj : dist s (W.root j)=1) (dk : dist s (W.root k)=1) :
    ∃ (E : FourFork B.G B.c (D.neighbor (port j))) (T : SingleArm E (W.root k)),
      E.neighbor (port 1)=v ∧ E.arm (port 1)=D.arm (port j) ∧
      ∀ V : NaturalArmWitnesses T, V.root 1=W.root i ∧
        ∃ p q : Fin 3, 1≠p ∧ 1≠q ∧ p≠q ∧ dist (W.root k) (V.root p)=2 ∧
          dist (W.root k) (V.root q)=1 ∧ V.root p=W.root j ∧ V.root q=s := by
  obtain ⟨E,back,edge,one|two⟩ := S.receiver_cases (by omega) (by omega) dual j
  · obtain ⟨t,T⟩ := one
    obtain ⟨V⟩ := naturalArmWitnesses_nonempty T hn hm dual
    have root := (W.abb_inactive_reciprocity V hn hm dual i j k 1 ij ik jk ci bj dk rfl back).1
    subst t
    exact ⟨E,T,back,edge,fun V => (W.abb_inactive_reciprocity V hn hm dual i j k 1 ij ik jk ci bj dk rfl back).2⟩
  · obtain ⟨x,y,first,second,_,last⟩ := two
    exact (W.abb_inactive_double_arm_impossible hn hm dual i j k ij ik jk ci bj dk E rfl back edge x y first second last).elim

/-- The inactive port of an AAB star meets an opposite-bank AAB star or
a star with two true arms. This also identifies the physical receiver for
the residual double-arm case. -/
theorem NaturalArmWitnesses.physical_aab_inactive_edge (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2) (bk : dist s (W.root k)=1) :
    ∃ E : FourFork B.G B.c (D.neighbor (port k)),
      E.neighbor (port 1)=v ∧ E.arm (port 1)=D.arm (port k) ∧
      ((∃ t, ∃ T : SingleArm E t, dist s t=1 ∧
        ∀ V : NaturalArmWitnesses T, dist t (V.root 1)=1 ∧ ∀ l, l≠1 → dist t (V.root l)=2) ∨
       ∃ x y, E.neighbor (0,false)=B.G.terminal x ∧ E.neighbor (0,true)=B.G.terminal y ∧
         dist x y=2 ∧ CutParity.Ordinary B.G (E.neighbor (1,true))) := by
  obtain ⟨E,back,edge,one|two⟩ := S.receiver_cases (by omega) (by omega) dual k
  · obtain ⟨t,T⟩ := one
    obtain ⟨V⟩ := naturalArmWitnesses_nonempty T hn hm dual
    have classify (U : NaturalArmWitnesses T) := W.aab_inactive_neighbor U hn hm dual i j k 1 ij ik jk ai aj bk rfl back
    exact ⟨E,back,edge,Or.inl ⟨t,T,(classify V).1,fun U => (classify U).2⟩⟩
  · exact ⟨E,back,edge,Or.inr two⟩

end Karzanov.DoubleClique
