import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeRichRate

/-! The certified branch returned by the batched bridge search spends
the two recursive shore prices in the order computed by the real graph. -/
namespace Multiflow.DoubleClique.Island.BridgeMassOrder
open AlgorithmArithmeticSparse BridgeRepair BridgeSew BridgeRouting BridgePacketRead
variable {n m : ℕ} {G : Network n m}

theorem ofCut_work (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (recur : ∀ (H : Network n m) (d : Fin H.nE→ℕ),UnitFour H d → (∀j,d j=1) →
      ordinaryMass H d<ordinaryMass G c → Work (Table H d)) (limit : Bool→ℕ)
    (tagged : ∀ g t,let ans := BridgeCountCompact.tagged hn hm c normal one cut.edge cut.ordinary cut.side cut.separates cut.closed recur g t
      ans.ops+BridgeFastStep.childRead ans.value.val≤limit g)
    (rich : ∀ g,BridgeRichCompact.budget G (∑j,bankCapacity c cut.edge cut.side g j)≤limit g) :
    let f := first (scores c cut.edge cut.side).value
    (ofCut hn hm c normal nd single one conn cut recur).ops ≤
      (G.nV*(n+m)+48*G.nE+4)+(BridgeFastStep.assemblyPrice G+6*BridgeFastStep.scalarPrice G+
        3*limit f+limit (!f)) :=
  Nat.add_le_add (scores_ops c cut.edge cut.side) (BridgeCountCompact.run_work hn hm c normal nd single one conn
    cut.edge cut.ordinary cut.side cut.separates cut.closed recur _ limit tagged rich)

end Multiflow.DoubleClique.Island.BridgeMassOrder
