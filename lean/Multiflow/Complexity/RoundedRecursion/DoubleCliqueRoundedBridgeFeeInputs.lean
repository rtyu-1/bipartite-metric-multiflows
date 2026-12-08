import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeStep
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichDifferential

/-! A rich callback is supplied with the first pair from its own physical
bank, including when both banks are rich. Changing its internal square
read fees has the same effect as adding the charge determined by that
bank's selected pair. -/
namespace Multiflow.DoubleClique.Island.RoundedBridge

open AlgorithmArithmeticSparse OptimizedPricing BridgeRouting BridgeSew EdgePriceQuery
open BridgeBatchSearch (Cut)
open RoundedMidpointLeaf (AnySquareFee)
variable {n m : ℕ} {G : Network n m}

def selectedRichFee (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G)
    (g : Bool) (fee : AnySquareFee) : ℕ :=
  let c := bankCapacity (G:=G) stock cut.edge cut.side g
  match BridgeBankLedger.firstPair (BridgeBankLedger.measure G c).value.2 with
  | some (.inl a,.inl _) => RoundedRichBridge.pairCharge pn pm c (.inl a) (@fee)
  | some (.inr a,.inr _) => RoundedRichBridge.pairCharge pn pm c (.inr a) (@fee)
  | _ => 0

theorem selectedRich_fee (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G)
    (g : Bool) (cached : Fin G.nE→ℕ) (same : cached=bankCapacity (G:=G) stock cut.edge cut.side g)
    (s t : Terminal n m) (chosen : BridgeBankLedger.firstPair (BridgeBankLedger.measure G
      (bankCapacity (G:=G) stock cut.edge cut.side g)).value.2=some (s,t)) (apart : dist s t=2) (rooted)
    (fee : AnySquareFee) :
    let raw := selectedRich pn pm stock cut g cached same s t chosen apart rooted
    selectedRich pn pm stock cut g cached same s t chosen apart rooted (@fee) =
      {raw with ops := raw.ops + selectedRichFee pn pm stock cut g (@fee)} := by
  have h := RoundedRichBridge.intervals_fee pn pm cached s t apart rooted (@fee)
  have fee_eq : selectedRichFee pn pm stock cut g (@fee) = RoundedRichBridge.pairCharge pn pm cached s (@fee) := by
    subst cached
    simp only [selectedRichFee,chosen]
    cases s <;> cases t <;> first | rfl | simp [dist] at apart
  dsimp only [selectedRich]
  rw [fee_eq]
  generalize RoundedRichBridge.ofIntervals pn pm cached s t apart rooted (@fee) = charged at h ⊢
  generalize RoundedRichBridge.ofIntervals pn pm cached s t apart rooted = real at h ⊢
  cases charged; cases real
  exact congrArg₂ Work.mk h.1 h.2

theorem gatePrice_cached (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G)
    (g : Bool) (t : T n m) (cached : Fin G.nE→ℕ) (same : cached=bankCapacity (G:=G) stock cut.edge cut.side g) :
    gatePrice pn pm stock cut g t cached same =
      RoundedScalar.report (G:=GateQuery.contract G (gateVertex cut.edge g) t) pn pm
        (bankCapacity (G:=G) stock cut.edge cut.side g) := by
  exact congrArg (fun d => RoundedScalar.report (G:=GateQuery.contract G (gateVertex cut.edge g) t) pn pm d) same

end Multiflow.DoubleClique.Island.RoundedBridge
