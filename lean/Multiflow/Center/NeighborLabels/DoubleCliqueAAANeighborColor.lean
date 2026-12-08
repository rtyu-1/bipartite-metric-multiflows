import Multiflow.Center.NeighborLabels.DoubleCliqueAAANeighbor
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborDeficit
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveSameRoot

/-! At an AAA star every ordinary edge admits the chosen pure-half
corner. A single-arm neighbor across that edge cannot have an
opposite-color terminal arm. All deficit inequalities below use the
same original stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- At an opposite-color receiver, selecting the half-flow on a port of a
two-active source makes both nonshared receiver deficits exact on that
very stock. All three source loads are bounded simultaneously. -/
theorem NaturalArmWitnesses.two_active_receiver_exact (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h : Fin 3) (ij : i≠j)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) (cross : dist s t=1) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ l, load F (D.arm (port l)) ≤ 1/2) ∧
      ∀ l, l≠h → T.deficit F (barrierRow t (V.root l) l) = 2 := by
  obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ij
  have names := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price _) (W.price _)
  have pj : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [← names] using W.price j
  obtain ⟨F,valid,sat,caps,half,ends⟩ := S.two_active_receiver T hn hm dual
    i j k h ij ik jk across back _ ai (W.price i) pj
  refine ⟨F,valid,sat,caps,?_⟩
  intro l lh
  obtain ⟨q,hq,lq⟩ := (by decide +kernel : ∀ h l : Fin 3, h≠l → ∃ q, h≠q ∧ l≠q) h l lh.symm
  have upper := T.two_active_neighbor_deficit_sum V F valid sat h l q lh.symm hq lq
    s (W.root i) ai cross half ends
  have lower (k) : 2 ≤ T.deficit F (barrierRow t (V.root k) k) := by
    have b := (T.deficit_bound F (barrierRow t (V.root k) k) valid sat).1
    simpa [V.price k] using b
  linarith only [upper,lower l,lower q]

/-- This restriction also applies at AAB sources: an opposite nomination
on a nonshared port of an opposite-color receiver must be the source root. -/
theorem NaturalArmWitnesses.two_active_neighbor_nomination (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h l : Fin 3) (ij : i≠j) (lh : l≠h)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) (cross : dist s t=1)
    (opp : dist t (V.root l)=1) : V.root l=s := by
  obtain ⟨F,valid,sat,caps,exactRows⟩ :=
    W.two_active_receiver_exact V hn hm dual i j h ij ai aj across back cross
  exact S.exact_neighbor_nomination T hn hm dual i h l lh across back _ cross opp (V.price l)
    F valid sat (exactRows l lh) (fun p _ => by rw [B.one,Nat.cast_one]; linarith only [caps p])

/-- A single-arm neighbor of an AAA star has a root on the same
terminal bank. The choice of shared port on either star is arbitrary. -/
theorem NaturalArmWitnesses.aaa_neighbor_not_opposite (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m)
    (sc : dist s c = 2) (aaa : ∀ l, W.root l = c) (i h : Fin 3)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : dist s t ≠ 1 := by
  intro cross
  have next (l : Fin 3) : l≠l+1 := by fin_cases l <;> decide
  have active (l : Fin 3) : dist s (W.root l)=2 := by rw [aaa,sc]
  have prices (l) : S.price (barrierRow s c l) = -2 := by simpa only [aaa l] using W.price l
  obtain ⟨F,valid,sat,caps,exactRows⟩ := W.two_active_receiver_exact V hn hm dual
    i (i+1) h (next i) (active _) (active _) across back cross
  have away : V.root (h+1) ≠ t := by
    intro e
    have d := V.table.barrier_distance (h+1) _ rfl
    change 2 ≤ siteDist (natural (V.root (h+1))) (natural t) at d
    rw [e,natural_self] at d
    contradiction
  apply S.aaa_receiver_deficit_ne_two T hn hm dual c sc prices i h (h+1) (next h).symm
    across back _ cross away (V.price _) F valid sat _ (exactRows _ (next h).symm)
  intro l _
  rw [B.one,Nat.cast_one]
  linarith only [caps l]

/-- Across an active edge of a two-active source, a same-bank receiver
has exactly the nominated terminal as its actual root. -/
theorem NaturalArmWitnesses.two_active_neighbor_root (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i j h : Fin 3) (ij : i≠j)
    (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (bank : dist s t≠1) : t=W.root i := by
  obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ij
  have names := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price _) (W.price _)
  have sharp : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [names] using W.price j
  obtain ⟨F,valid,sat,_,_,ends⟩ := S.two_active_receiver T hn hm dual
    i j k h ij ik jk across back _ ai (W.price i) sharp
  exact (ends.receiver_root_cases T valid sat bank).resolve_left
    (W.two_active_receiver_root_ne V hn hm dual i j h ij ai aj across back)

/-- Each of the three ports of an AAA star leads to its nominated
terminal whenever the neighbor has a single true arm. -/
theorem NaturalArmWitnesses.aaa_neighbor_root (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m)
    (sc : dist s c = 2) (aaa : ∀ l, W.root l = c) (i h : Fin 3)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : t=c := by
  have other : i≠i+1 := by fin_cases i <;> decide
  have active (l : Fin 3) : dist s (W.root l)=2 := by rw [aaa,sc]
  have bank := W.aaa_neighbor_not_opposite V hn hm dual c sc aaa i h across back
  exact (W.two_active_neighbor_root V hn hm dual i (i+1) h other
    (active _) (active _) across back bank).trans (aaa i)

end Karzanov.DoubleClique
