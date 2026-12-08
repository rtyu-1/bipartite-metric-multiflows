import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareEntryFees
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge

/-! An untagged rich bank prices its actual doubled, compacted, reindexed
square and charges the same restoration when those query fees are varied. -/
namespace Multiflow.DoubleClique.Island.RoundedRichBridge
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly BridgePacketRead RoundedMidpointLeaf
open private UnitGraph resized dims localEuler from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private tag_separates swap_dist from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding
open private localSquare twoPole pooled from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
open private indexedSquare from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedIndexedSquare
variable {n m r : ℕ} {G : Network n m}

private def castBill {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (fee : AnySquareFee) : ℕ := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact ((Visits.bankReads H eu).map (fun read : SelectorPriceVisits.Query 2 q => fee read.1 read.2)).sum

private theorem local_fee {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (fee : AnySquareFee) :
    (localSquare eq pos H eu (@fee)).value=(localSquare eq pos H eu).value ∧
    (localSquare eq pos H eu (@fee)).ops=(localSquare eq pos H eu).ops+castBill eq pos H eu (@fee) := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact Visits.indexed_fee H eu fee

def bankCharge (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) (fee : AnySquareFee) :=
  castBill (dims hr Q c).1 (dims hr Q c).2 (resized Q c).value.graph (localEuler Q c) (@fee)

private theorem two_fee (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) (fee : AnySquareFee) :
    (twoPole hr Q c (@fee)).value=(twoPole hr Q c).value ∧
    (twoPole hr Q c (@fee)).ops=(twoPole hr Q c).ops+bankCharge hr Q c (@fee) := by
  let T := (resized Q c).value
  have child := local_fee (dims hr Q c).1 (dims hr Q c).2 T.graph (localEuler Q c) (@fee)
  refine ⟨Subtype.ext ?_,?_⟩
  · exact congrArg (fun rows : ForkGridPhase.Answer T.graph (fun _ => 1) 1 =>
      UnitCopyRead.mergeCopies Q (doubleCapacity (G:=Q) c) (T.recover (fun _ => 1) rows).val) child.1
  · dsimp only [twoPole,bankCharge]
    rw [child.2]
    ac_rfl

set_option maxHeartbeats 1400000 in
private theorem pooled_fee (hr : 0<r) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀ x y,tag x≠tag y → dist (tag x) (tag y)=dist x y) (c : Fin G.nE→ℕ)
    (sep : ∀ F : Stock G, Feasible G c F → ∀z∈F,0<z.2 → tag z.1.src≠tag z.1.dst) (fee : AnySquareFee) :
    (pooled hr tag metric c sep (@fee)).value=(pooled hr tag metric c sep).value ∧
    (pooled hr tag metric c sep (@fee)).ops=(pooled hr tag metric c sep).ops+
      bankCharge hr (Pooling.network G tag) c (@fee) := by
  have inner := two_fee hr (Pooling.network G tag) c (@fee)
  refine ⟨Subtype.ext (congrArg (fun ans : Table (Pooling.network G tag) c =>
    (Pooling.readCountsWithWork G tag 1 ans.val).value) inner.1),?_⟩
  dsimp only [pooled]
  rw [inner.1,inner.2]
  ac_rfl

def pairCharge (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s : Terminal n m) (fee : AnySquareFee) :=
  match s with
  | .inl a => bankCharge hm (Pooling.network G (Pooling.ownerTag a)) c (@fee)
  | .inr a => bankCharge hn (Pooling.network G fun z => Pooling.ownerTag a z.swap) c (@fee)

theorem intervals_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s t : Terminal n m) (apart rooted)
    (fee : AnySquareFee) :
    (ofIntervals hn hm c s t apart rooted (@fee)).value=(ofIntervals hn hm c s t apart rooted).value ∧
    (ofIntervals hn hm c s t apart rooted (@fee)).ops=(ofIntervals hn hm c s t apart rooted).ops+
      pairCharge hn hm c s (@fee) := by
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      apply pooled_fee
      · exact Pooling.owner_metric a
      · intro F valid z hz pos
        have ends := rooted F valid z hz pos
        exact tag_separates a b _ _ z.1.distinct ends.1 ends.2
    | inr b => simp [dist] at apart
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b =>
      apply pooled_fee
      · intro x y ne
        exact (Pooling.owner_metric a x.swap y.swap ne).trans (swap_dist x y)
      · intro F valid z hz pos
        have ends := rooted F valid z hz pos
        apply tag_separates a b _ _
        · intro eq
          exact z.1.distinct (by simpa using congrArg Sum.swap eq)
        · change dist (.inr a : Terminal n m).swap z.1.src.swap + dist (.inr b : Terminal n m).swap z.1.src.swap = 2
          simpa only [swap_dist] using ends.1
        · change dist (.inr a : Terminal n m).swap z.1.dst.swap + dist (.inr b : Terminal n m).swap z.1.dst.swap = 2
          simpa only [swap_dist] using ends.2

end Multiflow.DoubleClique.Island.RoundedRichBridge
