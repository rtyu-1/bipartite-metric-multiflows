import Multiflow.Center.NeighborLabels.DoubleCliqueABBNeighborColor
import Multiflow.Center.NeighborLabels.DoubleCliqueABBReceiverSameBank
import Multiflow.Center.TerminalArms.DoubleCliqueSharedActiveReceiver

/-! Active ports of all three single-arm profiles on a pair of adjacent
single-arm stars. Each direction uses its own original optimal stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- The far arm has the source's bank and its nomination on the shared
edge is the actual terminal of the source arm. -/
theorem NaturalArmWitnesses.active_receiver_nomination (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i h : Fin 3)
    (active : dist s (W.root i)=2) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port h)=v) : dist s t=2 ∧ V.root h=s := by
  by_cases more : ∃ j, i≠j ∧ dist s (W.root j)=2
  · obtain ⟨j,ij,aj⟩ := more
    obtain ⟨eq,backRoot⟩ := W.two_active_reciprocity V hn hm dual i j h ij active aj across back
    exact ⟨eq ▸ active,backRoot⟩
  let j := i+1
  let k := i+2
  obtain ⟨ij,ik,jk⟩ := (by decide +kernel : ∀ i : Fin 3, i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  have opp (l) (il : i≠l) : dist s (W.root l)=1 :=
    (W.root_distance_cases l).resolve_right (fun a => more ⟨l,il,a⟩)
  have bj := opp j ij
  have dk := opp k ik
  have st := W.abb_neighbor_distance V hn hm dual i j k h ij ik jk active bj dk across back
  obtain ⟨F,valid,sat,caps,half,ends⟩ := W.abb_receiver T hn hm dual i j k h ij ik jk across back bj dk
  have arms := S.abb_same_bank_arm_ends T F valid sat caps i j k h ij ik jk across
    _ _ _ bj dk st (W.price i) (W.price j) (W.price k) ends
  exact ⟨st,T.rooted_reciprocal_receiver F valid sat h s (V.root h) st half
    (fun a mem pos l r path => let e := ends a mem pos l r path; ⟨e.sharedIn,e.sharedOut⟩) arms (V.price h)⟩

/-- On every active edge joining two single-arm stars, the actual roots
are distinct and on the same bank, and each port nominates the actual
root of the other star. This includes ABB--ABB edges. -/
theorem NaturalArmWitnesses.active_reciprocity (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i h : Fin 3)
    (active : dist s (W.root i)=2) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port h)=v) : dist s t=2 ∧ W.root i=t ∧ V.root h=s := by
  obtain ⟨st,y⟩ := W.active_receiver_nomination V hn hm dual i h active across back
  have ts : dist t s = dist s t := by exact_mod_cast NeighborBounds.sym t s
  have rev : dist t (V.root h)=2 := by rw [y,ts,st]
  exact ⟨st,(V.active_receiver_nomination W hn hm dual h i rev back across).2,y⟩

end Karzanov.DoubleClique
