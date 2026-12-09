import Multiflow.Complexity.Recursion.DoubleCliqueSwitchRowsWork
import Multiflow.Complexity.Recursion.DoubleCliqueSwitchGraphWork
import Multiflow.Complexity.Recursion.DoubleCliqueSwitchReadWork
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension

/-! One materialized padded graph and one inverse projection per live cone
piece. Bounds refer to its actual row table and are independent of the
generator coefficient and rational input denominator. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly StockLanes SparseTurns.SwitchGraph AlgorithmArithmeticSparse
open private compactRows_size from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
variable {n m k : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}

private abbrev Child (g : GeneratorCore.Piece G l) := FourGraph G g (unitRows g)
private abbrev Supply (g : GeneratorCore.Piece G l) := FourCap G g (unitRows g)

def withMaterializedChild {β : (H : Network n m) → (Fin H.nE→ℕ) → Type}
    (g : GeneratorCore.Piece G l) (solve : (H : Network n m) → (d : Fin H.nE→ℕ) → β H d) :
    Work (β (Child g) (Supply g)) :=
  let R := ResidualUnit G g
  let forward := unitRowsWithSearchWork g
  let turns := rowsWithWork R forward.value
  let frame := SwitchFrame.prepare R turns.value
  ⟨frame.value.run R turns.value solve,forward.ops+turns.ops+frame.ops⟩

set_option maxHeartbeats 1200000 in
theorem withMaterializedChild_eq {β : (H : Network n m) → (Fin H.nE→ℕ) → Type}
    (g : GeneratorCore.Piece G l) (solve : (H : Network n m) → (d : Fin H.nE→ℕ) → β H d) :
    (withMaterializedChild g solve).value=solve (Child g) (Supply g) := by
  simp only [withMaterializedChild,SwitchFrame.Prepared.run_eq,unitRowsWithSearchWork_eq,rowsWithWork_eq]

def projectedChild (g : GeneratorCore.Piece G l) (ps : Counts (Child g)) : Work (Counts (ResidualUnit G g)) :=
  recoverCompactWithWork (ResidualUnit G g) (unitRows g) ps

theorem projectedChild_eq (g : GeneratorCore.Piece G l) (ps : Counts (Child g)) :
    (projectedChild g ps).value=recoverCompact (ResidualUnit G g) (unitRows g) ps := recoverCompactWithWork_eq (ResidualUnit G g) (unitRows g) ps

/-- Divide the switch setup, forward support searches, and inverse reads
by the scale of the actual padded child. -/
theorem piece_bounds {β : (H : Network n m) → (Fin H.nE→ℕ) → Type}
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (hk : 0<k)
    (solve : (H : Network n m) → (d : Fin H.nE→ℕ) → β H d)
    (answer : Counts (Child g)) (positive : ∀ z∈answer,0<z.2)
    (fit : Feasible (Child g) (Supply g) (interpret k answer)) :
    let C := LaneClass.count n m
    let D := childDimension G
    (withMaterializedChild g solve).ops ≤ (16*C+64)*D^3+(180*(C+1)^2+1500)*D^2 ∧
      (projectedChild g answer).ops≤40*(k+1)*D^2 := by
  let R := ResidualUnit G g
  let rows := unitRows g
  let turns := compactRows R rows
  let H := network R turns
  let P := FourValent.Pad.graph H
  let D := childDimension G
  let C := LaneClass.count n m
  have size : 2+P.nV+P.nE≤D := piece_child_dimension g adm
  have padV : P.nV=H.nV := rfl
  have padE : P.nE=H.nE+H.nV*2 := by simp [P,FourValent.Pad.graph,FourValent.Pad.Edge]
  have vEq : H.nV=R.nV+2*R.nE+turns.length := rfl
  have room : 1+R.nV+R.nE+turns.length≤D := by omega
  have large : 1≤D := by omega
  have dims : 1+R.nV+R.nE≤D := by omega
  have capE : R.nE+1≤D := by omega
  have search := (unitRows_search_work g).trans (Nat.mul_le_mul_left C
    (Nat.mul_le_mul capE (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : 1+R.nE+R.nV≤D) 2))))
  have tables := (rowsWithWork_ops R rows (unitRows_size g)).trans
    (Nat.mul_le_mul_left (180*(C+1)^2) (Nat.pow_le_pow_left dims 2))
  have graphOps := SwitchFrame.prepare_ops R turns room
  have build := Nat.add_le_add (Nat.add_le_add search tables) graphOps
  have read := recoverCompactWithWork_ops R rows hk answer positive fit
  have terminals := (OptimizedPricing.SparseNewton.QueryBudget.terminal_count R).trans (by omega : R.nV≤D)
  have base := Nat.mul_le_mul (by omega : R.nV≤D) terminals
  have row := Nat.mul_le_mul (by omega : H.nV≤D) (by omega : 16+2*turns.length≤18*D)
  have out := Nat.mul_le_mul (by omega : R.nV+17≤18*D) (Nat.mul_le_mul_left k (by omega : H.nE≤D))
  exact ⟨build.trans_eq (by ring),read.trans ((Nat.add_le_add (Nat.add_le_add base row) out).trans (by
    nlinarith only [Nat.zero_le (D*D),Nat.zero_le (k*(D*D))]))⟩

end Multiflow.DoubleClique.GeneratorChannels
