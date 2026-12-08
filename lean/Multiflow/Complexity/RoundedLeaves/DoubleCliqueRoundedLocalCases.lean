import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver

/-! Equations for the three price-bearing branches of the connected
empty-cut solver. The bridge reuses its measured callback receipt. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly LiveCore BridgeMassOrder
open RoundedMidpointLeaf
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}
    (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (d : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : d.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)

private abbrev select := MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ price
private theorem even (d : FrozenInput G c price) : InnerEuler G c :=
  fun v hv => by rw [d.normal.2 v hv]; decide

theorem local_midpoint (hit : (select hn hm price (G:=G) (c:=c)).value.hit=true) (fee : AnySquareFee) :
    let s := select hn hm price (G:=G) (c:=c)
    let r := RoundedMidpointLeaf.solveHit (G:=G) (by omega) (by omega) c d.normal.1 (even price d)
      price d.attained nd s.value hit fee
    let out := CompressedEmpty.positiveRows r
    localRowsWithCalls (@centers) hn hm price d nd reach empty next (@fee)=
      .quiet ⟨out.value,s.ops+out.ops⟩ := by
  dsimp only [localRowsWithCalls,select] at *
  rw [dif_pos hit]

theorem local_canonical (no : (select hn hm price (G:=G) (c:=c)).value.hit=false)
    (miss : (BridgeBatchSearch.run G).hit=none) (fee : AnySquareFee) :
    let s := select hn hm price (G:=G) (c:=c)
    let scan := BridgeBatchSearch.run G
    let r := RoundedCanonicalLeaf.closedCanonical (by omega) (by omega) (centers hn hm) price d nd reach
      empty (s.value.same.symm.trans no) (scan.miss miss) (@fee)
    let out := CompressedEmpty.positiveRows r
    localRowsWithCalls (@centers) hn hm price d nd reach empty next (@fee)=
      .quiet ⟨out.value,s.ops+scan.ops+out.ops⟩ := by
  dsimp only [localRowsWithCalls,select] at *
  rw [dif_neg (Bool.eq_false_iff.mp no)]
  split
  · rename_i bad; simp [miss] at bad
  · rfl

theorem local_bridge_fee (no : (select hn hm price (G:=G) (c:=c)).value.hit=false)
    (cut : BridgeBatchSearch.Cut G) (hit : (BridgeBatchSearch.run G).hit=some cut) (fee : AnySquareFee) :
    localRowsWithCalls (@centers) hn hm price d nd reach empty next (@fee)=
      localRowsWithCalls (@centers) hn hm price d nd reach empty next := by
  dsimp only [localRowsWithCalls,select] at *
  rw [dif_neg (Bool.eq_false_iff.mp no),dif_neg (Bool.eq_false_iff.mp no)]
  split
  · rfl
  · rename_i bad; simp [hit] at bad

end Karzanov.DoubleClique.Island.RoundedMixed
