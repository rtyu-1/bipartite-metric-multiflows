import Multiflow.Algorithm.TightEdges.DoubleCliqueScopedPhysicalLeaf
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedExecutionRate

/-! The connected nonempty-cut leaf returns its sewn unit rows and
charges every counter of the physical frozen solver to the component. -/
namespace Multiflow.DoubleClique.Island.MixedFrozenConnected
open CutParity
open GeneratorAssembly LiveCore Frozen ForkGridPhase AlgorithmArithmeticSparse
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def read (hn : 3≤n) (hm : 3≤m) (base : ℕ) (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (live : data.cut≠[]) : Work (UnitCleanup.Rows G c 2) :=
  let B : Frozen.Instance n m := ⟨G,c,data.one,data.core,data.cut,data.correct⟩
  let h := PhysicalBlock.measured B data.normal reach live (by omega) (by omega) nd
  ⟨⟨h.paths.val,h.paths.property,fun z mem => by
    have unit := PhysicalBlock.measured_unit_rows B data.normal reach live (by omega) (by omega) nd z mem
    omega⟩,h.edgeOps+h.siteOps+h.localOps+h.portProbes+h.parseOps+h.walkOps+h.fragmentOps+h.setupOps+h.indexOps⟩

theorem read_work (hn : 3≤n) (hm : 3≤m) (base : ℕ) (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (live : data.cut≠[]) {S b B : ℕ}
    (dim : 1+G.nV+G.nE≤S) (size : S≤20*(b+1)) (fits : b+1≤B) :
    (read hn hm base data nd reach live).ops≤MixedExecutionRate.Q B*(BridgeMassOrder.score G c+1)*BridgeTreeCredit.localPrice b := by
  let J : Frozen.Instance n m := ⟨G,c,data.one,data.core,data.cut,data.correct⟩
  let s := BridgeMassOrder.score G c
  have measured := PhysicalBlock.measured_leaf_work J data.normal reach live (by omega) (by omega) nd
    (1200*S) (Nat.mul_le_mul_left 1200 dim)
  change (read hn hm base data nd reach live).ops≤620000*s*ForkTagPhases.rate (1200*S) at measured
  have leaf := Nat.mul_le_mul_left s (MixedExecutionRate.frozen size fits)
  calc
    _ ≤ 620000*s*ForkTagPhases.rate (1200*S) := measured
    _ = s*(620000*ForkTagPhases.rate (1200*S)) := by ring
    _ ≤ s*(MixedExecutionRate.Q B*BridgeTreeCredit.localPrice b) := leaf
    _ ≤ (s+1)*(MixedExecutionRate.Q B*BridgeTreeCredit.localPrice b) :=
      Nat.mul_le_mul_right _ (Nat.le_succ s)
    _ = _ := by ring

end Multiflow.DoubleClique.Island.MixedFrozenConnected
