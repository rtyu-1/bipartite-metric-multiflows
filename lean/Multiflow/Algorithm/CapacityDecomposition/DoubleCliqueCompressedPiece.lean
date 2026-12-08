import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedOptimal
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorForward

/-! A positive lattice generator reduces directly to one sparse physical
four-valent unit graph. An integral tail needs no recursive call. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly
variable {n m : ℕ} {G : Network n m} {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l)

def unitRows := forwardCounts G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)

theorem unitRows_optimal (adm : Admissible G l) :
    Optimal (ResidualUnit G g) (fun _ => 1) (interpret g.den (unitRows g)) := by
  have pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  have spec := forwardCounts_spec G g.den g.paths g.parity pos
  exact compressed_optimal G g.den g.paths g.parity pos (g.residual_spec adm).1 _ spec.1 spec.2.2

theorem piece_four_spec (adm : Admissible G l) :
    let H := FourGraph G g (unitRows g)
    Island.UnitFour H (FourCap G g (unitRows g)) ∧
      H.nV+H.nE ≤ 3*G.nV+(20*LaneClass.count n m+8)*((4*LaneClass.count n m+2)*G.nE) :=
  four_spec G g adm _ (unitRows_optimal g adm)

/-- Complete physical generator adapter. Positive tails use the literal child
from `piece_four_spec`; the closed branch returns the reserved integral paths. -/
def solvePiece (adm : Admissible G l) (K : ℕ) (positive : 0<K) (solver : BoundedReduction.UnitSolver n m K) :
    {rows : Counts G // Optimal G g.capacity (interpret K rows) ∧ OnGrid K (interpret K rows)} := by
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  if zero : RawPaths.rewardUnits (ReserveCore.tails g.den g.paths) = 0 then
    have best : Optimal G g.residual (interpret K ([] : Counts G)) := by
      refine ⟨⟨by simp [interpret],by simp [interpret,load]⟩, fun F fit => ?_⟩
      have h := (g.residual_spec adm).1.2 F fit
      rw [RawPaths.value_interpret,zero,Nat.cast_zero,zero_div] at h
      simpa [interpret,value] using h
    exact ⟨ReserveCore.restore g.den K g.paths [], ReserveCore.restore_correct pos positive
      (g.optimal adm).1 g.parity (fun _ => rfl) best⟩
  else
    have spec := forwardCounts_spec G g.den g.paths g.parity pos
    exact solveWithRows G g adm (unitRows g) spec.1 spec.2.2 K positive solver

end Multiflow.DoubleClique.GeneratorChannels
