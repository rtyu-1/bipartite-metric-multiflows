import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder

/-! A nonempty frozen component pays the arithmetic of its actual physical
reports from its own share of the parent's bridge score. -/
namespace Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
open CutParity GeneratorAssembly ForkGridPhase
variable {n m : ℕ}

open private collectRows from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks in
set_option maxHeartbeats 1600000 in
theorem measured_unit_rows (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    ∀ z∈(measured B normal connected nonempty hn hm nd).paths.val,z.2=1 := by
  have packed (p : Packed B.G) (ok : p.2.valid=true) :
      ∀z∈(readPacked p ok).paths,z.2=1 := by
    rw [readPacked,WalkTrace.readMetered_paths]
    intro z mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  dsimp only [measured,collectWithSetup,collectRows]
  exact packed _ _

theorem measured_leaf_work (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c)
    (S : ℕ) (ambient : compactScope B.G≤S) :
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps+out.fragmentOps+out.setupOps+out.indexOps ≤
      620000*BridgeMassOrder.score B.G B.c*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  have tight := measured_indexed_work_shared B normal connected nonempty hn hm nd S ambient
  obtain ⟨e,_⟩ := List.exists_mem_of_ne_nil B.cut nonempty
  have pos : 0<B.G.nE := Nat.zero_lt_of_lt e.isLt
  have sumCap : (∑j,B.c j)=B.G.nE := by simp [B.one]
  have ratio : 310000*(1+B.G.nE)≤620000*BridgeMassOrder.score B.G B.c := by
    unfold BridgeMassOrder.score
    omega
  exact tight.trans (Nat.mul_le_mul_right _ ratio)

end Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
