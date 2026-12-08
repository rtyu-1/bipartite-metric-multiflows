import Multiflow.Center.NeighborLabels.DoubleCliqueNeighborTurnRoles
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
import Multiflow.Center.TerminalArms.DoubleCliqueOppositeNeighborTurns
import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficitMasses

/-! The two nonshared split witnesses at the receiver have combined
deficit at most four on the actual half-unit stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed NeighborBounds
open Karzanov.SplitLoss.Physical (left right)
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV}
  {E : FourFork B.G B.c w} {t : Terminal n m}

private theorem turn_reward {F : Stock B.G} (sat : SaturatedPairing B.G B.c F)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) {s c : Terminal n m}
    (sc : dist s c=2) (st : dist s t=1) (ends : ReceivingTurnEnds E F s c t i)
    (x y : Terminal n m) (a) (mem : a∈F) (pos : 0<a.2) (l r : Fin 4) (lr : l≠r)
    (T : Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r) :
    4 - (siteDist (natural a.1.src) (fill t (barrierRow t x j) (slot l)) : ℝ) -
      siteDist (natural a.1.dst) (fill t (barrierRow t x j) (slot r)) +
    (4 - (siteDist (natural a.1.src) (fill t (barrierRow t y k) (slot l)) : ℝ) -
      siteDist (natural a.1.dst) (fill t (barrierRow t y k) (slot r))) ≤
      turnWeight (rd t x) (rd t y) (physicalRole i j l) (physicalRole i j r) := by
  have d := ends a mem pos l r T
  have rl := physicalRoles i j l r ij
  have rr := physicalRoles i j r l ij
  have two : rd a.1.src a.1.dst=2 := by exact_mod_cast sat.2 a mem pos
  have bound := weighted_turn s c t x y a.1.src a.1.dst (physicalRole i j l) (physicalRole i j r)
    (fun eq => lr (rl.1 eq)) two sc st (fun h => d.armIn (rl.2.1 h))
    (fun h => d.armOut (rr.2.1 h)) (fun h => d.sharedIn (rl.2.2 h)) (fun h => d.sharedOut (rr.2.2 h))
  obtain ⟨al,bl⟩ := physicalPins t x y i j k ij ik jk l
  obtain ⟨ar,br⟩ := physicalPins t x y i j k ij ik jk r
  rw [al,bl,ar,br]
  simp only [natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  unfold reward rd at bound
  linarith only [bound]

/-- The two nonshared deficits at an opposite-colored receiver total at
most four. No constraint on the far ends of a free-to-free turn is used. -/
theorem SingleArm.two_active_neighbor_deficit_sum (T : SingleArm E t) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s c : Terminal n m)
    (same : dist s c=2) (opposite : dist s t=1)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2) (ends : ReceivingTurnEnds E F s c t i) :
    T.deficit F (barrierRow t (W.root j) j) + T.deficit F (barrierRow t (W.root k) k) ≤ 4 := by
  let P := ports E
  let M := mass F P
  let p := rd t (W.root j)
  let q := rd t (W.root k)
  have paid := pair_invoice T F (barrierRow t (W.root j) j) (barrierRow t (W.root k) k)
    valid.1 i j k ij ik jk 8 (2*q) (2*p) (4-2*p) (4-2*q) (8-2*p-2*q)
    (turn_reward sat ij ik jk same opposite ends (W.root j) (W.root k))
  obtain ⟨_,zero,a₂,h₂,_,_,_,_,_,zmax,low,high⟩ := T.opposite_neighbor_turns F valid sat
    i j k ij ik jk s opposite half ends.shared_rooted
  change M 0 (ordinaryPort i)=0 at zero
  change M 0 (ordinaryPort k)=1-M 0 (ordinaryPort j) at a₂
  change M (ordinaryPort i) (ordinaryPort k)=1/2-M (ordinaryPort i) (ordinaryPort j) at h₂
  change _ ≤ M 0 (ordinaryPort i)*8 + M 0 (ordinaryPort j)*(2*q) +
    M 0 (ordinaryPort k)*(2*p) + M (ordinaryPort i) (ordinaryPort j)*(4-2*p) +
    M (ordinaryPort i) (ordinaryPort k)*(4-2*q) + M (ordinaryPort j) (ordinaryPort k)*(8-2*p-2*q) at paid
  rw [zero,a₂,h₂,zero_mul,zero_add] at paid
  have names (l : Fin 3) : rd t (W.root l)=1 ∨ rd t (W.root l)=2 := by
    have h := W.table.barrier_distance l (natural (W.root l)) rfl
    rw [siteDist_symm,natural_distance] at h
    have bound (a b : Terminal n m) : dist a b≤2 := by
      cases a <;> cases b <;> simp [dist] <;> split <;> decide
    rcases (show dist t (W.root l)=1 ∨ dist t (W.root l)=2 by have := bound t (W.root l); omega) with e|e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)
  exact paid.trans (invoice p q _ _ _ (names j) (names k) zmax low high)

end
end Karzanov.DoubleClique.Island.ExteriorPrice
