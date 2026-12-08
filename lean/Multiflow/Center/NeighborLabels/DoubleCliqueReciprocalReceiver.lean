import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborBounds

import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficitTurns
import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum

/-! When the far terminal is the companion named by the two active
source witnesses, its split row on the shared edge must point back to
the source terminal. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit NeighborBounds
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
variable {n m : ℕ} {G : Network n m}

open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked

private theorem reciprocal_turn (s c y : Terminal n m) (h : Fin 3) (p : Route G)
    (l r : Fin 4) (lr : l ≠ r) (e : DirectedTurnEnds s c c h p l r) (same : dist s c = 2)
    (two : dist p.src p.dst = 2) :
    4 - (siteDist (natural p.src) (fill c (barrierRow c y h) (slot l)) : ℝ) -
        siteDist (natural p.dst) (fill c (barrierRow c y h) (slot r)) ≤
      (if 0=l ∨ 0=r then (4-2*(dist s y : ℝ)) else 0) +
      (if ordinaryPort h=l ∨ ordinaryPort h=r then -(4-2*(dist s y : ℝ)) else 0) := by
  have tags (k : Fin 4) : fill c (barrierRow c y h) (slot k) =
      natural (if 0=k ∨ ordinaryPort h=k then c else y) := by fin_cases h <;> fin_cases k <;> rfl
  have apart : (0 : Fin 4) ≠ ordinaryPort h := by fin_cases h <;> decide
  obtain ⟨sc,bank⟩ := (distance_class s c).mp same
  have source (hs : p.src=c) : p.dst=s := by
    rcases e.sameBank ((congrArg terminalBlue hs).trans bank.symm) with ⟨left,_⟩|⟨_,right⟩
    · exact (sc (left.symm.trans hs)).elim
    · exact right
  have dest (hc : p.dst=c) : p.src=s := by
    have color := ((distance_class p.src p.dst).mp two).2
    rcases e.sameBank (color.trans ((congrArg terminalBlue hc).trans bank.symm)) with ⟨left,_⟩|⟨_,right⟩
    · exact left
    · exact (sc (right.symm.trans hc)).elim
  have free := tri p.src y p.dst
  rw [sym y p.dst] at free
  have endpoints : rd p.src p.dst = 2 := by exact_mod_cast two
  have span : rd s c = 2 := by exact_mod_cast same
  have sep := tri s y c
  rw [sym y c] at sep
  have zeroC := zero c
  simp only [rd] at free endpoints span sep zeroC
  simp only [tags,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  by_cases shl : ordinaryPort h=l
  · have al : (0 : Fin 4) ≠ l := fun eq => apart (eq.trans shl.symm)
    have shr : ordinaryPort h ≠ r := fun eq => lr (shl.symm.trans eq)
    obtain ⟨sa,cb⟩ := e.sharedIn shl.symm
    by_cases ar : 0=r <;> simp [lr,Ne.symm lr,shl,shr,al,ar,sa,cb] <;> linarith only [span,sep,zeroC]
  by_cases shr : ordinaryPort h=r
  · have ar : (0 : Fin 4) ≠ r := fun eq => apart (eq.trans shr.symm)
    obtain ⟨ca,sb⟩ := e.sharedOut shr.symm
    by_cases al : 0=l <;> simp [lr,Ne.symm lr,shl,shr,al,ar,ca,sb] <;> linarith only [span,sep,zeroC]
  by_cases al : 0=l
  · have ar : (0 : Fin 4) ≠ r := fun eq => lr (al.symm.trans eq)
    have ca := e.armIn al.symm
    simp [lr,Ne.symm lr,al,ar,shl,shr,ca,source ca]
  by_cases ar : 0=r
  · have cb := e.armOut ar.symm
    simp [lr,Ne.symm lr,al,ar,shl,shr,cb,dest cb]
  simp [lr,Ne.symm lr,al,ar,shl,shr]
  linarith only [free,endpoints]

variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {c : Terminal n m}

/-- For a receiver rooted at the source's companion, its sharp row at
the shared port can nominate only the original source root. -/
theorem SingleArm.reciprocal_receiver (R : SingleArm E c) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (h : Fin 3) (s y : Terminal n m)
    (same : dist s c=2) (half : load F ((ports E).edge (ordinaryPort h))=1/2)
    (ends : ReceivingTurnEnds E F s c c h) (sharp : R.price (barrierRow c y h) = -2) : y=s := by
  let P := ports E
  let K : ℝ := 4-2*(dist s y:ℝ)
  let hit (p : Route B.G) (k : Fin 4) : ℝ := if p.uses (P.edge k) then 1 else 0
  let upper (p : Route B.G) := hit p 0 * K + hit p (ordinaryPort h) * (-K)
  have pay := (R.deficit_turn_bound F (barrierRow c y h) valid.1 upper (by
    intro a _ _ out
    have off (k : Fin 4) : a.1.uses (P.edge k) = false := Bool.eq_false_iff.mpr
      (fun use => out _ (List.contains_iff_mem.mp use) ⟨k,rfl⟩)
    simp [upper,hit,off]) (by
      intro a mem pos l r ne T
      have e := ends a mem pos l r T
      have flag (k : Fin 4) (t : ℝ) : (if k=l ∨ k=r then t else 0) = hit a.1 k * t := by
        have used := use_iff (E.arm.injective.comp slot_bijective.1) a.1 T k
        change (a.1.uses (P.edge k)=true) ↔ _ at used
        by_cases yes : k=l ∨ k=r
        · simp [hit,yes,used.mpr yes]
        · have no := Bool.eq_false_iff.mpr (fun h => yes (used.mp h))
          simp [hit,no,yes]
      exact (reciprocal_turn s c y h a.1 l r ne e same (sat.2 a mem pos)).trans_eq
        (congrArg₂ (·+·) (flag 0 K) (flag (ordinaryPort h) (-K))))).1
  have arm := E.joined (0,false)
  rw [R.root] at arm
  have incident : (B.G.edge (P.edge 0)).1 = B.G.terminal c ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal c := by
    rcases arm with a|a <;> simp [P,ports,slot,a]
  have full : load F (P.edge 0)=1 := by
    simpa only [B.one,Nat.cast_one] using incident_full_of_terminalLoad valid c (sat.1 c) _ incident
  change load F (P.edge (ordinaryPort h))=1/2 at half
  have amount : bill F upper = K/2 := by
    simp only [upper,hit,bill_add,bill_mul,load_flag,full,half]
    ring
  have low := (R.deficit_bound F (barrierRow c y h) valid sat).1
  rw [sharp] at low
  norm_num at low
  rw [amount] at pay
  dsimp only [K] at pay
  have zero : dist s y = 0 := by exact_mod_cast (by linarith only [low,pay,Nat.cast_nonneg (α:=ℝ) (dist s y)] : (dist s y:ℝ)=0)
  exact (PriceFour.roots_equal ((siteDist_eq_zero _ _).mp (by rw [natural_distance,zero,Nat.mul_zero]))).symm

end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- When the receiving true arm belongs to the active companion root,
the two split witnesses nominate one another's true terminal on their
shared physical edge. -/
theorem NaturalArmWitnesses.two_active_reciprocal (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j h : Fin 3) (ij : i≠j) (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v)
    (companion : t=W.root i) : V.root h=s := by
  subst t
  obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ij
  have eq := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price j) (W.price i)
  have sharp : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [eq] using W.price j
  obtain ⟨F,valid,sat,_,half,ends⟩ := S.two_active_receiver T hn hm dual i j k h ij ik jk across back
    (W.root i) ai (W.price i) sharp
  exact T.reciprocal_receiver F valid sat h s (V.root h) ai half ends (V.price h)

end Karzanov.DoubleClique
