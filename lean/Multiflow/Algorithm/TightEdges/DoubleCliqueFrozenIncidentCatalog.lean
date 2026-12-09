import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentSites

/-! The computed frozen catalog shares the original edge pins across
all blocks. Only the recorded boundary edges of a block can trigger
additional site queries for that block. -/
namespace Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
open PositiveSweepWork
variable {n m : ℕ}

def prepareIncident (B : Instance n m) (hn : 0<n) (hm : 0<m) (connected : Connected B)
    (nonempty : B.cut≠[]) (fallback : Terminal n m) : Catalog B fallback :=
  prepareWith B hn hm fallback fun U pins source =>
    IncidentSites.measured B hn hm connected nonempty U pins source fallback

theorem prepareIncident_work (B : Instance n m) (hn : 0<n) (hm : 0<m) (connected : Connected B)
    (nonempty : B.cut≠[]) (fallback : Terminal n m) :
    let C := prepareIncident B hn hm connected nonempty fallback
    C.edgeOps ≤ B.G.nE*allowance (1+B.G.nV+B.G.nE) ∧
    C.siteOps ≤ 4*B.G.nE*(allowance (2+B.G.nV+B.G.nE)+1) := by
  constructor
  · exact (prepare_work B hn hm fallback).1
  · let I := B.componentIndex
    let cost := allowance (2+B.G.nV+B.G.nE)+1
    let fee (U : CutParity.Component B.G B.c) := 2*(PortBudget.edges B.G U.val).length*cost
    let bound := prepareWith_siteOps B hn hm fallback
      (fun U pins src => IncidentSites.measured B hn hm connected nonempty U pins src fallback)
      fee (fun U pins src => IncidentSites.measured_work B hn hm connected nonempty U pins src fallback)
    apply bound.trans
    change (∑ i : Fin I.ids.length,2*(PortBudget.edges B.G (I.equiv i).val).length*cost) ≤ _
    rw [←Finset.sum_mul,←Finset.mul_sum]
    have total := Nat.mul_le_mul_left 2 (PortBudget.total_edges I)
    apply Nat.mul_le_mul_right cost
    omega

end Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
