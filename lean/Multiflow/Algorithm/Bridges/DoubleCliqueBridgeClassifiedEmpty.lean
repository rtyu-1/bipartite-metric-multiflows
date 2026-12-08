import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork

/-! A connected component with empty cut returns half-grid routes from
a midpoint solve or from recursive calls on the shores of an ordinary
bridge. The child calls descend in ordinary mass. -/
namespace Multiflow.DoubleClique.Island.BridgeArchiveLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing LiveCore CutParity NoSleeves
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

def classifiedEmpty (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (empty : data.cut=[])
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ),UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G c → Work (ForkGridPhase.Answer H d 2)) :
    Work (ForkGridPhase.Answer G c 2) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let selection := MidpointLeafWork.probe G c ⟨0,pn⟩ ⟨0,pm⟩ base
  let result : Work (ForkGridPhase.Answer G c 2) :=
    if mid : selection.value.hit=true then
      MidpointLeafWork.solveHit pn pm c data.normal.1 (fun v h => by rw [data.normal.2 v h]; decide) base data.attained nd selection.value mid
    else
      let miss := selection.value.same.symm.trans (Bool.eq_false_iff.mpr mid)
      let scan := BridgeBatchSearch.run G
      let out := match bridge : scan.hit with
        | none => (no_center_after_miss hn hm classify base data nd reach empty miss (scan.miss bridge)).elim
        | some cut =>
          let connected := connected_of_reach reach
          BridgeMassOrder.ofCut hn hm c data.normal nd (unique pn pm base data nd connected empty miss)
            data.one connected cut recur
      ⟨out.value,scan.ops+out.ops⟩
  exact ⟨result.value,selection.ops+result.ops⟩

end Multiflow.DoubleClique.Island.BridgeArchiveLeaf
