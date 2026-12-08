import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmImpossible
import Multiflow.Center.TerminalArms.DoubleCliqueActiveNeighborInventory
import Multiflow.Center.TerminalArms.DoubleCliqueActiveReciprocity

/-! The active-edge statement on the physical graph. Its input names
only one star and one active port. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- Every active port leads to a single-arm site with the nominated
terminal as its actual root. Every natural witness system at the far
site nominates the original terminal back on this same physical edge. -/
theorem NaturalArmWitnesses.physical_active_edge (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i : Fin 3) (active : dist s (W.root i)=2) :
    ∃ (E : FourFork B.G B.c (D.neighbor (port i))) (T : SingleArm E (W.root i)),
      E.neighbor (port 1)=v ∧ E.arm (port 1)=D.arm (port i) ∧
        ∀ V : NaturalArmWitnesses T, V.root 1=s := by
  obtain ⟨E,back,edge,one|two⟩ := S.receiver_cases (by omega) (by omega) dual i
  · obtain ⟨t,T⟩ := one
    obtain ⟨V⟩ := naturalArmWitnesses_nonempty T hn hm dual
    have root := (W.active_reciprocity V hn hm dual i 1 active rfl back).2.1
    subst t
    exact ⟨E,T,back,edge,fun V => (W.active_reciprocity V hn hm dual i 1 active rfl back).2.2⟩
  · obtain ⟨x,y,hx,hy,_,ordinary⟩ := two
    exact (W.active_double_arm_impossible hn hm dual i active E rfl back edge x y hx hy ordinary).elim

end Karzanov.DoubleClique
