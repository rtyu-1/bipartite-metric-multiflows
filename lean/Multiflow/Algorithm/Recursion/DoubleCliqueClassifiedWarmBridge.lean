import Multiflow.Algorithm.Recursion.DoubleCliqueScopedWarm
import Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedEmpty
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget

/-! Read half-grid paths by following the actual sequence of local edits,
compact ordinary components, and detected bridge shores. Recursing into
a shore strictly lowers the mass of ordinary physical edges. Finite
certificate enumeration is unnecessary at every fuel level. -/
namespace Multiflow.DoubleClique.Island.ClassifiedWarmBridge
open AlgorithmArithmeticSparse GeneratorAssembly ForkGridPhase LiveCore Frozen
variable {n m : ℕ}

private def drive (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m) :
    (fuel : ℕ) → (G : Network n m) → (c : Fin G.nE→ℕ) → UnitFour G c →
    ForkTagPotential.mass G c<fuel → Work (Answer G c 2)
  | 0,_,_,_,impossible => False.elim (by omega)
  | f+1,G,c,normal,room => by
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let finish : ScopedWarm.Finish n m 2 (ForkTagPotential.mass G c) ℕ := fun H d base input parent => by
      let leaf : ScopedFrozenBins.ConnectedWithin n m 2 (ForkTagPotential.mass H d) :=
        fun J z value data direct reach below => by
          if live : data.cut≠[] then
            let B : Frozen.Instance n m := ⟨J,z,data.one,data.core,data.cut,data.correct⟩
            let a := PhysicalBlock.measured B data.normal reach live hn hm direct
            exact ⟨a.paths,a.edgeOps+a.siteOps+a.localOps+a.portProbes+a.parseOps+a.walkOps+a.fragmentOps+a.setupOps+a.indexOps⟩
          else
            apply BridgeArchiveLeaf.classifiedEmpty hn hm classify value data direct reach (Decidable.of_not_not live)
            intro K b four _ descent
            have fall : ForkTagPotential.mass K b<ForkTagPotential.mass J z := by
              simpa only [ForkTagPotential.mass_eq] using descent
            exact drive hn hm classify f K b four (by omega)
      let localRun := ScopedFrozenBins.runWithinMass pn pm (by decide : 0<2) H d base input leaf
      let a := localRun.value
      exact (⟨RawPaths.positiveCounts a.val,RawPaths.positiveCounts_optimal a.property,
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩,localRun.ops+a.val.length)
    let r := ScopedWarm.run hn hm (by decide : 0<2) G c normal finish
    let t := r.2.1
    exact ⟨⟨r.1.paths,r.1.optimal⟩,r.2.2+t.forkOps+t.selectorOps+t.forkReadOps+t.tagReadOps+
      t.cleanupOps+t.cleanupReadOps+t.compactOps+t.boundaryOps+t.compactReadOps+t.payload⟩

/-- Invoke only genuine smaller ordinary-mass shore subproblems. The work
counter is returned by the same recursion as the optimal physical rows. -/
def solve (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (G : Network n m) (c : Fin G.nE→ℕ) (normal : UnitFour G c) : Work (Answer G c 2) :=
  let live : (∑ e,c e)≤G.nE := (Finset.sum_le_sum (fun e (_ : e∈Finset.univ) => normal.1 e)).trans_eq (by simp)
  drive hn hm classify (G.nE+1) G c normal (Nat.lt_succ_of_le ((ForkTagPotential.mass_le G c).trans live))

end Multiflow.DoubleClique.Island.ClassifiedWarmBridge
