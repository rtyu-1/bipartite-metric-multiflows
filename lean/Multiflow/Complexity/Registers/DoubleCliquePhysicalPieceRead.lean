import Multiflow.Complexity.Arithmetic.DoubleCliqueConeReadVolume

/-! Return the original physical edge read fee of the actual child rows.
The read packet is shared by the certified output and its charge. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly RawPaths
variable {n m K : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}

def physicalPieceRead (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (hk : 0<K) (rows : Counts (ResidualUnit G g))
    (child : {ps : Counts (FourGraph G g rows) // Optimal _ (FourCap G g rows) (interpret K ps)})
    (fit : Feasible _ (fun _ => 1) (interpret g.den rows))
    (forward : value (interpret g.den (ReserveCore.tails g.den g.paths)) ≤ value (interpret g.den rows)) :
    {out : Counts G // Optimal G g.capacity (interpret K out) ∧ OnGrid K (interpret K out)} × ℕ :=
  let stock := StockLanes.recoverCompact _ rows (positiveCounts child.val)
  let read := readCompressedWithWork G g.den g.paths g.parity (positiveCounts stock)
  (⟨ReserveCore.restore g.den K g.paths read.1,(recoverWithRows G g adm rows fit forward K hk child).property⟩,read.2)

theorem physicalPieceRead_work (g : GeneratorCore.Piece G l) (adm : Admissible G l) (hk : 0<K)
    (rows : Counts (ResidualUnit G g))
    (child : {ps : Counts (FourGraph G g rows) // Optimal _ (FourCap G g rows) (interpret K ps)})
    (fit : Feasible _ (fun _ => 1) (interpret g.den rows))
    (forward : value (interpret g.den (ReserveCore.tails g.den g.paths)) ≤ value (interpret g.den rows)) :
    (physicalPieceRead g adm hk rows child fit forward).2 ≤ ConeReadVolume.pieceBudget G K := by
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let opt := compressed_optimal G g.den g.paths g.parity pos (g.residual_spec adm).1 rows fit forward
  let best := StockLanes.recoverCompact_optimal _ rows _ pos (piece_compressed_euler G g adm) opt
    (positiveCounts child.val) (positiveCounts_optimal child.property)
  exact piece_read_work G g adm hk _ best.1.1

end Multiflow.DoubleClique.GeneratorChannels
