import Multiflow.Center.TerminalArms.DoubleCliqueDoubleArmAdjacency
import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmImpossible
import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveDoubleImpossible

/-! Every ordinary neighbor of a double-arm vertex is an AAB star.
The edge to the double-arm vertex is its unique inactive port. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- Every witness system at a single-arm site adjacent to two terminal
arms has the same-side nominations at its two unshared ports. -/
theorem NaturalArmWitnesses.aab_of_double_receiver (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G) (h : Fin 3)
    (E : FourFork B.G B.c w) (across : D.neighbor (port h)=w) (back : E.neighbor (1,false)=v)
    (edge : E.arm (1,false)=D.arm (port h)) (x y : Terminal n m)
    (hx : E.neighbor (0,false)=B.G.terminal x) (hy : E.neighbor (0,true)=B.G.terminal y)
    (last : CutParity.Ordinary B.G (E.neighbor (1,true))) :
    dist s (W.root h)=1 ∧ ∃ c, dist s c=2 ∧ ∀ j, j≠h → W.root j=c := by
  have inactive : dist s (W.root h)≠2 := fun act =>
    W.active_double_arm_impossible hn hm dual h act E across back edge x y hx hy last
  cases W.pattern with
  | aaa c sc names => exact (inactive ((congrArg (dist s) (names h)).trans sc)).elim
  | aab c b k sc sb atK others =>
    have hk : h=k := by
      by_contra ne
      exact inactive ((congrArg (dist s) (others h ne)).trans sc)
    subst k
    exact ⟨atK ▸ sb,c,sc,others⟩
  | abb c b d i sc sb sd _ atI next tail =>
    have nc : dist s (W.root i)=2 := atI ▸ sc
    have nb : dist s (W.root (i+1))=1 := next ▸ sb
    have nd : dist s (W.root (i+2))=1 := tail ▸ sd
    have ⟨ne1,ne2,ne12⟩ := (by decide +kernel : ∀ i : Fin 3, i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
    rcases (by decide +kernel : ∀ i h : Fin 3, h=i ∨ h=i+1 ∨ h=i+2) i h with rfl|rfl|rfl
    · exact (inactive nc).elim
    · exact (W.abb_inactive_double_arm_impossible hn hm dual i (i+1) (i+2) ne1 ne2 ne12 nc nb nd
        E across back edge x y hx hy last).elim
    · exact (W.abb_inactive_double_arm_impossible hn hm dual i (i+2) (i+1) ne2 ne1 ne12.symm nc nd nb
        E across back edge x y hx hy last).elim

/-- From either of the two physical ordinary arms, obtain its receiving
single-arm star and the AAB profile of every witness chosen there. -/
theorem Island.CenterCase.double_arm_neighbor_aab (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (x y : Terminal n m) (dx : D.neighbor (0,false)=B.G.terminal x) (dy : D.neighbor (0,true)=B.G.terminal y)
    (ord : ∀ j : Bool, CutParity.Ordinary B.G (D.neighbor (1,j))) (j : Bool) :
    ∃ (E : FourFork B.G B.c (D.neighbor (1,j))) (t : Terminal n m) (T : SingleArm E t),
      E.neighbor (port 1)=v ∧ E.arm (port 1)=D.arm (1,j) ∧
      ∀ W : NaturalArmWitnesses T, dist t (W.root 1)=1 ∧
        ∃ c, dist t c=2 ∧ ∀ i, i≠1 → W.root i=c := by
  obtain ⟨E,t,T,back,edge⟩ := B.double_arm_neighbor_single D (by omega) (by omega) dual x y dx dy ord j
  refine ⟨E,t,T,back,edge,?_⟩
  intro W
  cases j
  · exact W.aab_of_double_receiver hn hm dual 1 D back rfl edge.symm x y dx dy (ord true)
  · let A := D.permuted (Equiv.swap ((1,false) : FourPorts) (1,true))
    exact W.aab_of_double_receiver hn hm dual 1 A back rfl edge.symm x y dx dy (ord false)

end Karzanov.DoubleClique
