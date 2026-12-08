import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedPiece
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOutputSize

/-! Prepare the sparse unit-flow rows and the physical greedy switch rows.
Both reports use the same decomposition, coalescing and greedy matching
results for the row list and the arithmetic counter. -/
namespace Multiflow.DoubleClique.StockLanes
open GeneratorAssembly SparseTurns SparseTurns.SwitchGraph AlgorithmArithmeticSparse
open OptimizedPricing.SparseNewton.Prepared
open private compact_balance from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
variable {n m : ℕ}

private def cachedKeys (G : Network n m) (roots : Vector (Option (Terminal n m)) G.nV) : List (Key G) :=
  ((List.finRange (LaneClass.count n m*G.nV)).map finProdFinEquiv.symm).filter fun j => roots[j.2.val].isNone

/-- One signed-class search per row, one pass over its lane occurrences,
one table scan, two key filters per greedy report, and each actual greedy
numerator comparison/subtraction. -/
def rowsWithWork (G : Network n m) (ps : Counts G) : Work (List (Row G)) :=
  let C := LaneClass.count n m
  let roots := ownerTable G
  let used := lanes G ps
  let cells := compactWithCount G used
  let ks := cachedKeys G roots.value
  let reports := SparseTurns.reports (PhysicalLane.uses G cells.1) ks (compact_balance G ps)
  let rows := reports.flatMap fun r => r.2.1
  let matched := (reports.map fun r => r.2.2).sum
  ⟨rows,roots.ops+(12*C+4)*ps.length+12*cells.2+12*(C*(G.nE*2))+
    8*(C*G.nV+1)+16*(ks.length+1)*(cells.1.length+1)+matched⟩

theorem rowsWithWork_eq (G : Network n m) (ps : Counts G) :
    (rowsWithWork G ps).value=compactRows G ps := rfl

theorem rowsWithWork_ops (G : Network n m) (ps : Counts G) (sparse : ps.length≤LaneClass.count n m*G.nE) :
    let C := LaneClass.count n m
    let S := 1+G.nV+G.nE
    (rowsWithWork G ps).ops≤180*(C+1)^2*S^2 := by
  let C := LaneClass.count n m
  let S := 1+G.nV+G.nE
  let B := (C+1)*S
  have E : G.nE≤S := by dsimp [S];omega
  have V : G.nV≤S := by dsimp [S];omega
  have t := (OptimizedPricing.SparseNewton.QueryBudget.terminal_count G).trans V
  have sa : 1≤S := by dsimp [S];omega
  have sb : S≤B := Nat.le_mul_of_pos_left _ (by omega)
  have C1 : C+1≤B := Nat.le_mul_of_pos_right _ sa
  have b1 : 1≤B := sa.trans sb
  have mass : C*G.nE≤B := Nat.mul_le_mul (by omega) E
  have verts : C*G.nV+1≤B := by
    have z := Nat.mul_le_mul_left C V
    dsimp [B]; nlinarith only [z,sa]
  have cels : C*(G.nE*2)≤2*B := by nlinarith only [mass]
  have len : (cachedKeys G (ownerTable G).value).length≤C*G.nV :=
    (List.length_filter_le ..).trans_eq (by simp [C])
  have clean := compact_size G (lanes G ps)
  obtain ⟨add,matchwork⟩ := compact_matching_work G ps
  have old : ps.length≤B := sparse.trans mass
  have tab := (owner_table_ops G).trans (Nat.mul_le_mul (V.trans sb) (t.trans sb))
  have signed : (12*C+4)*ps.length≤16*B*B := Nat.mul_le_mul (by omega) old
  have additions := add.trans (Nat.mul_le_mul old (E.trans sb))
  have chargedMatch : (SparseTurns.reports (PhysicalLane.uses G (compact G (lanes G ps))) (keys G)
      (compact_balance G ps) |>.map fun r => r.2.2).sum≤12*B := by
    apply matchwork.trans
    change 12*C*G.nE≤12*B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ mass
  change (SparseTurns.reports (PhysicalLane.uses G (compactWithCount G (lanes G ps)).1)
    (cachedKeys G (ownerTable G).value) (compact_balance G ps) |>.map fun r => r.2.2).sum≤12*B at chargedMatch
  have width : (compactWithCount G (lanes G ps)).1.length+1≤3*B := by
    change (compact G (lanes G ps)).length+1≤3*B
    change _≤C*(G.nE*2) at clean
    omega
  have filtered := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega : (cachedKeys G (ownerTable G).value).length+1≤B)) width
  change (ownerTable G).ops+(12*C+4)*ps.length+12*(compactWithCount G (lanes G ps)).2+
    12*(C*(G.nE*2))+8*(C*G.nV+1)+16*((cachedKeys G (ownerTable G).value).length+1)*
    ((compactWithCount G (lanes G ps)).1.length+1)+_≤_
  have lin : B≤B*B := Nat.le_mul_of_pos_right _ b1
  have bound : 180*(C+1)^2*S^2=180*B^2 := by dsimp [B];ring
  rw [bound]
  nlinarith only [tab,signed,Nat.mul_le_mul_left 12 additions,Nat.mul_le_mul_left 12 cels,
    Nat.mul_le_mul_left 8 verts,filtered,chargedMatch,lin,Nat.zero_le (B*B)]

end Multiflow.DoubleClique.StockLanes

namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly AlgorithmArithmeticSparse
variable {n m : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}

private def forwardAssembly (g : GeneratorCore.Piece G l) :=
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let slots := slotFlow G g.den pos g.paths g.parity
  let j := compressedFlow G g.den g.paths g.parity slots
  SparseLaneStock.assemble _ j (compressedFlow_conserved G g.den g.paths g.parity slots
    (slot_total G g.den pos g.paths g.parity))

/-- The linear output size and physical support-search work of all signed
flows of this generator, independent of its common denominator. -/
def unitRowsWithSearchWork (g : GeneratorCore.Piece G l) : Work (Counts (ResidualUnit G g)) :=
  let a := forwardAssembly g
  ⟨a.rows,a.searchOps⟩

theorem unitRowsWithSearchWork_eq (g : GeneratorCore.Piece G l) :
    (unitRowsWithSearchWork g).value=unitRows g := rfl

theorem unitRows_size (g : GeneratorCore.Piece G l) :
    (unitRows g).length≤LaneClass.count n m*(ResidualUnit G g).nE := (forwardAssembly g).size

theorem unitRows_search_work (g : GeneratorCore.Piece G l) :
    let H := ResidualUnit G g
    (unitRowsWithSearchWork g).ops ≤ LaneClass.count n m*((H.nE+1)*(16*(1+H.nE+H.nV)^2)) :=
  (forwardAssembly g).search_bound

end Multiflow.DoubleClique.GeneratorChannels
