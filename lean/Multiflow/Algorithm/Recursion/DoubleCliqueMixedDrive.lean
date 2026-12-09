import Multiflow.Algorithm.Recursion.DoubleCliqueMixedInduction
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedEmptyConnected
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedFrozenConnected

/-! The closed recursive driver uses the sewn frozen walk on a nonempty
cut. On an empty cut it follows the actual midpoint, bridge or center
branch, carrying the certified gate frontier into its large shore. -/
namespace Multiflow.DoubleClique.Island.MixedSharp
open CutParity GeneratorAssembly AlgorithmArithmeticSparse LiveCore
open BridgeMassOrder BridgeTreeCredit MixedTreeCredit BridgeGateQueue MixedExecutionRate

abbrev Classification := ∀ {a b : ℕ}, 3≤a → 3≤b → AlgorithmCorrect.Classified a b

private def physicalReader (centers : Classification) (root : ℕ) :
    ConnectedReader root (K (root+1)) (Q (root+1)) := by
  intro n m hn hm b top G c price data nd reach rank next
  if empty : data.cut=[] then
    let r := MixedEmptyConnected.read centers hn hm root b top price data nd reach empty rank next
    refine ⟨r,?_⟩
    intro D dim size _
    simpa [empty,r] using
      MixedEmptyConnected.read_work centers hn hm root b top price data nd reach empty rank next dim size
  else
    let r := MixedFrozenConnected.read hn hm price data nd reach empty
    refine ⟨r,?_⟩
    intro D dim size _
    have ne : data.cut.isEmpty=false := by
      cases h : data.cut with
      | nil => exact False.elim (empty h)
      | cons => rfl
    simpa [ne,r] using MixedFrozenConnected.read_work hn hm price data nd reach empty dim size
      (show b+1≤root+1 by omega)

/-- Solve from the inherited frontier and scalar certificate. Each recursive
shore uses the same coefficients and a strictly smaller integer rank. -/
def drive {n m : ℕ} (centers : Classification) (root fuel : ℕ) (hn : 3≤n) (hm : 3≤m)
    (G : Network n m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (seed : Seed (by omega : 0<n) (by omega : 0<m) G c) (b : ℕ)
    (rank : score G c≤b) (top : b≤root) (short : b<fuel)
    (width : 1+G.nV+11*G.nE≤20*(b+1)) :
    { out : Work (UnitCleanup.Rows G c 2) // out.ops≤potential (K (root+1)) (Q (root+1)) b seed.vs.length } :=
  driveUsing root K Q (physicalReader centers root)
    (MixedExecutionRate.four (root+1)) (fun size bound => MixedExecutionRate.scale size (by omega))
    fuel hn hm G c normal seed b rank top short width

end Multiflow.DoubleClique.Island.MixedSharp
