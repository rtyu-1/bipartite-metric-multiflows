import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedEmptyWork
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedChildDebit
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeDebit

/-! Select a single pair of numeric constants for the complete empty-cut
reader, valid at every recursive physical score below the root. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed
open GeneratorAssembly OptimizedPricing BridgeRepair BridgeRouting BridgeMassOrder BridgeTreeCredit MixedTreeCredit
open private RoundedBridge.smallRun RoundedBridge.largeRun from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeContinuation
open private MixedTreeCredit.grid_table from Multiflow.Algorithm.Recursion.DoubleCliqueGateBridgeDebit

/-- The additive fee pays the warm, frozen and empty component readers. -/
def queueCoefficient (frozen : ℕ) :=
  32*RoundedRankedWarm.priceCoefficient + frozen + 1300*20^2+RoundedLeafWork.leafCoefficient

/-- The leading coefficient reserves the rich shore cost and the physical
space required by the selected recursive children. -/
def rankCoefficient (A : ℕ) := 4*A + roundedRichCoefficient+2560*40^2+
  2*(10*RoundedLeafWork.queryCoefficient+4*882000+1920*40^2+19*A)+RoundedLeafWork.leafCoefficient

theorem cut_price (B A : ℕ) : CutPrice B (rankCoefficient A*(1+Nat.clog 2 B)^6) (A*(1+Nat.clog 2 B)^6) := by
  intro n m G hn hm grid c normal nd single one conn cut closed next nextPaid top room
  let L := (1+Nat.clog 2 B)^6
  let K := rankCoefficient A*L
  let Q := A*L
  let scan := scores c cut.edge cut.side
  let g := first scan.value
  let s := shoreScore c cut g
  let t := shoreScore c cut (!g)
  have order : s≤t ∧ s+t+1=score G c := physical_split (by omega : 0<n) c nd cut (one _)
  let small (u : Terminal n m) f p h := RoundedBridge.smallRun hn hm c normal nd single one cut g s
    (fun v => (shore_score_eq c cut g v).symm) (next s (by omega) (2*s+6)) u f p h
  let large (u : Terminal n m) f permit p h := RoundedBridge.largeRun hn hm c normal nd single one cut g grid t
    (fun v => (shore_score_eq c cut (!g) v).symm) closed (next t (by omega) 1) u f permit p h
  have even : InnerEuler G c := by intro v hv;rw [normal.2 v hv];decide
  let slots := 2+G.nV+G.nE
  have names : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have parent := RoundedLeafWork.bridge_local_price G room top
  have entry := BridgeGateQueue.overhead_scope (G:=G) (score G c) room
  have square : (score G c+1)^2≤localPrice (score G c) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have pos : 1≤L := Nat.one_le_pow _ _ (by omega)
  have rich : roundedRichFactor (score G c)+2560*40^2≤K := by
    have h := roundedRichFactor_at top
    change roundedRichFactor (score G c)≤roundedRichCoefficient*L at h
    dsimp only [K,rankCoefficient]
    nlinarith only [h,pos,Nat.zero_le (A*L),Nat.zero_le (RoundedLeafWork.queryCoefficient*L),
      Nat.zero_le (RoundedLeafWork.leafCoefficient*L)]
  have gates : 2*((10*RoundedLeafWork.queryCoefficient*L)+4*882000+1920*40^2+19*Q)≤K := by
    dsimp only [K,Q,rankCoefficient]
    nlinarith only [pos,Nat.zero_le (A*L),Nat.zero_le (roundedRichCoefficient*L),Nat.zero_le (RoundedLeafWork.leafCoefficient*L)]
  have out := rounded_measured_price (by omega : 2≤n) (by omega : 2≤m) c normal nd even single one conn cut g rfl
    small large (MixedTreeCredit.grid_table grid c normal one cut)
    K Q 40 slots (BridgeGateQueue.overhead G) (10*RoundedLeafWork.queryCoefficient*L) 882000
    (by dsimp [slots]; omega) (by dsimp [slots]; omega) (by dsimp [slots]; omega) (by dsimp [slots]; omega)
    (fun u f p h => RoundedBridge.smallRun_work hn hm c normal nd single one cut g s _ _ u f p h _
      (@nextPaid s (by omega) (2*s+6)))
    (fun u f a p h => RoundedBridge.largeRun_work hn hm c normal nd single one cut g grid t _ closed _ u f a p h _
      (@nextPaid t (by omega) 1)) parent (entry.trans (Nat.mul_le_mul_left _ square)) rich gates
  exact out

open private emptyRows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver

/-- One root fee pays all terminal and recursive empty-cut outcomes. -/
theorem empty_at (centers : MixedSharp.Classification) (frozen B : ℕ) {n m} {G : Network n m} {c : Fin G.nE→ℕ}
    (hn : 3≤n) (hm : 3≤m) (D b : ℕ) (fits : b+1≤B) (dim : 1+G.nV+G.nE≤D)
    (width : D≤20*(b+1)) (rank : score G c≤b) (price : ℕ) (data : LiveCore.FrozenInput G c price)
    (nd : NoSleeves.NoDirect c) (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (nextPay : ∀s (small : s<score G c) q, SolverPaid (rankCoefficient (queueCoefficient frozen)*(1+Nat.clog 2 B)^6)
      (queueCoefficient frozen*(1+Nat.clog 2 B)^6) s q (@next s small q)) :
    (emptyRows (@centers) hn hm price data nd reach empty next).ops≤
      (rankCoefficient (queueCoefficient frozen)*(1+Nat.clog 2 B)^6)*score G c*localPrice (score G c)+
        (queueCoefficient frozen*(1+Nat.clog 2 B)^6)*localPrice b := by
  let L := (1+Nat.clog 2 B)^6
  have positive : 1≤L := Nat.one_le_pow _ _ (by omega)
  apply empty_work (@centers) hn hm price data nd reach empty next nextPay (cut_price B (queueCoefficient frozen))
    (dim.trans width) rank fits
  · exact Nat.mul_le_mul_right _ (by unfold rankCoefficient;omega)
  · change 1300*20^2+RoundedLeafWork.leafCoefficient*L≤queueCoefficient frozen*L
    unfold queueCoefficient
    nlinarith only [positive,Nat.zero_le (frozen*L),Nat.zero_le (RoundedRankedWarm.priceCoefficient*L)]

end Multiflow.DoubleClique.Island.RoundedMixed
