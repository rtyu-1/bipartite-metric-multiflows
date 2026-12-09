import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedEuler
import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts

/-! Exact transfer of optimality through the two sparse graph reductions.
The target denominator may differ from the generator's denominator. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly SparseTurns.SwitchGraph

variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2)

theorem compressed_optimal (pos : 0 < D)
    (old : Optimal G (ReserveCore.core D ps parity) (interpret D (ReserveCore.tails D ps)))
    (rows : Counts (compressed G D ps parity))
    (fit : Feasible _ (fun _ => 1) (interpret D rows))
    (forward : value (interpret D (ReserveCore.tails D ps)) ≤ value (interpret D rows)) :
    Optimal _ (fun _ => 1) (interpret D rows) := by
  refine ⟨fit,fun F good => ?_⟩
  obtain ⟨inside,up⟩ := projectCompressed_stock G D ps parity pos F good
  exact up.trans ((old.2 _ inside).trans forward)

theorem readCompressed_optimal (pos : 0 < D)
    (old : Optimal G (ReserveCore.core D ps parity) (interpret D (ReserveCore.tails D ps)))
    (rows : Counts (compressed G D ps parity))
    (fit : Feasible _ (fun _ => 1) (interpret D rows))
    (forward : value (interpret D (ReserveCore.tails D ps)) ≤ value (interpret D rows))
    {K : ℕ} (answer : Counts (compressed G D ps parity))
    (best : Optimal _ (fun _ => 1) (interpret K answer)) :
    Optimal G (ReserveCore.core D ps parity) (interpret K (readCompressedCounts G D ps parity answer)) := by
  obtain ⟨ok,down⟩ := readCompressed_feasible G D ps parity pos answer best.1
  exact ⟨ok,fun F good => (old.2 F good).trans (forward.trans ((best.2 _ fit).trans down))⟩

variable {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l)

abbrev ResidualUnit := compressed G g.den g.paths g.parity

abbrev FourGraph (rows : Counts (ResidualUnit G g)) :=
  FourValent.Pad.graph (network (ResidualUnit G g) (StockLanes.compactRows (ResidualUnit G g) rows))

abbrev FourCap (rows : Counts (ResidualUnit G g)) :=
  FourValent.Pad.cap (network (ResidualUnit G g) (StockLanes.compactRows (ResidualUnit G g) rows))

theorem four_spec (adm : Admissible G l) (rows : Counts (ResidualUnit G g))
    (best : Optimal _ (fun _ => 1) (interpret g.den rows)) :
    let child := FourGraph G g rows
    Island.UnitFour child (FourCap G g rows) ∧
      child.nV + child.nE ≤ 3*G.nV + (20*LaneClass.count n m+8)*((4*LaneClass.count n m+2)*G.nE) := by
  obtain ⟨four,bound,_⟩ := StockLanes.padded_compact_of_counts _ rows _
    (GeneratorCore.commonDen_pos _) (piece_compressed_euler G g adm) best
  obtain ⟨vertices,edges⟩ := piece_compressed_size G g
  exact ⟨four,bound.trans (Nat.add_le_add (by rw [vertices]) (Nat.mul_le_mul_left _ edges))⟩

/-- Read the actual path table returned by the four-valent solver. -/
def recoverWithRows (adm : Admissible G l) (rows : Counts (ResidualUnit G g))
    (fit : Feasible _ (fun _ => 1) (interpret g.den rows))
    (forward : value (interpret g.den (ReserveCore.tails g.den g.paths)) ≤ value (interpret g.den rows))
    (K : ℕ) (positive : 0 < K) (result : {ps : Counts (FourGraph G g rows) //
      Optimal _ (FourCap G g rows) (interpret K ps)}) :
    {answer : Counts G // Optimal G g.capacity (interpret K answer) ∧ OnGrid K (interpret K answer)} := by
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let old := (g.residual_spec adm).1
  let best := compressed_optimal G g.den g.paths g.parity pos old rows fit forward
  let childRows := RawPaths.positiveCounts result.val
  let childBest := RawPaths.positiveCounts_optimal result.property
  let recovered := RawPaths.positiveCounts (StockLanes.recoverCompact _ rows childRows)
  let valid := RawPaths.positiveCounts_optimal ((StockLanes.recoverCompact_optimal _ rows _ pos
    (piece_compressed_euler G g adm) best childRows childBest).1)
  let back := readCompressedCounts G g.den g.paths g.parity recovered
  have exactTail := readCompressed_optimal G g.den g.paths g.parity pos old rows fit forward recovered valid
  exact ⟨ReserveCore.restore g.den K g.paths back, ReserveCore.restore_correct pos positive
    (g.optimal adm).1 g.parity (fun _ => rfl) exactTail⟩

/-- Solve the four-valent child, expand both physical reductions, and
restore the integral part of the original generator. -/
def solveWithRows (adm : Admissible G l) (rows : Counts (ResidualUnit G g))
    (fit : Feasible _ (fun _ => 1) (interpret g.den rows))
    (forward : value (interpret g.den (ReserveCore.tails g.den g.paths)) ≤ value (interpret g.den rows))
    (K : ℕ) (positive : 0 < K) (solver : BoundedReduction.UnitSolver n m K) :
    {answer : Counts G // Optimal G g.capacity (interpret K answer) ∧ OnGrid K (interpret K answer)} := by
  let best := compressed_optimal G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
    (g.residual_spec adm).1 rows fit forward
  let result := solver (FourGraph G g rows) (FourCap G g rows) (four_spec G g adm rows best).1
  exact recoverWithRows G g adm rows fit forward K positive result

end Multiflow.DoubleClique.GeneratorChannels
