import Multiflow.Algorithm.CapacityDecomposition.DoubleCliquePreparedUnitPiece

/-! Public physical generator execution. The same cache of path weights,
signed coordinates and original-edge expansions feeds the positive-tail
solver and both inverse projections. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly Island RawPaths
variable {n m k : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}

abbrev PhysicalUnitPiece (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) := PreparedPiece G c k

namespace PreparedPiece
variable {c : Fin G.nE→ℕ} (r : PreparedPiece G c k)
abbrev answer := r.result.answer
abbrev scanOps := r.result.scanOps
abbrev readOps := r.result.readOps
abbrev originalReadOps := r.result.originalReadOps
abbrev finishOps := r.result.finishOps
abbrev switchOps := r.result.switchOps
end PreparedPiece

abbrev physicalUnitPieceWith (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :=
  preparedUnitPiece hk solver g adm

theorem physicalUnitPieceWith_closed (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (closed : rewardUnits (ReserveCore.tails g.den g.paths)=0) :
    let r := physicalUnitPieceWith hk solver g adm
    r.answer.val=ReserveCore.restore g.den k g.paths [] ∧
    (r.scanOps,r.readOps,r.originalReadOps,r.finishOps,r.switchOps)=(0,0,0,0,0) := by
  simp only [physicalUnitPieceWith,PreparedPiece.answer,PreparedPiece.scanOps,PreparedPiece.readOps,
    PreparedPiece.originalReadOps,PreparedPiece.finishOps,PreparedPiece.switchOps,preparedUnitPiece_eq]
  exact switchPieceRef_closed hk solver g adm closed

theorem physicalUnitPieceWith_live (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (live : rewardUnits (ReserveCore.tails g.den g.paths)≠0) :
    let r := physicalUnitPieceWith hk solver g adm
    let rows := unitRows g
    let child := solver _ _ (piece_four_spec g adm).1
    let start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
    let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    r.answer=old.1 ∧ (r.scanOps,r.readOps,r.originalReadOps,r.finishOps)=(child.scanOps,child.readOps,old.2,child.finishOps) := by
  simp only [physicalUnitPieceWith,PreparedPiece.answer,PreparedPiece.scanOps,PreparedPiece.readOps,
    PreparedPiece.originalReadOps,PreparedPiece.finishOps,preparedUnitPiece_eq]
  exact switchPieceRef_live hk solver g adm live

theorem switch_piece_with_bound (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let C := LaneClass.count n m
    let D := childDimension G
    (physicalUnitPieceWith hk solver g adm).switchOps ≤
      (16*C+64)*D^3+(180*(C+1)^2+1500)*D^2+40*(k+1)*D^2 := by
  simp only [physicalUnitPieceWith,PreparedPiece.switchOps,preparedUnitPiece_eq]
  exact switch_ref_bound hk solver g adm

theorem switch_cone_with_bound {p : ℕ} {c : Fin G.nE→ℕ} (hk : 0<k) (solver : FourSolver n m k)
    {S : CapacityRays.Start G c l p} (r : CapacityRays.ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (r.pieces.map fun w => (physicalUnitPieceWith hk solver w.piece adm).switchOps).sum ≤
      switchCoefficient k*N^4*L^10 := by
  simp only [physicalUnitPieceWith,PreparedPiece.switchOps,preparedUnitPiece_eq]
  exact switch_cone_ref_bound hk solver r adm

def physicalUnitPiece (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : PhysicalUnitPiece G g.capacity k := physicalUnitPieceWith hk (SharpUnitMethod.run hn hm hk method) g adm

theorem physicalUnitPiece_closed (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (closed : rewardUnits (ReserveCore.tails g.den g.paths)=0) :
    let r := physicalUnitPiece hn hm hk method g adm
    r.answer.val=ReserveCore.restore g.den k g.paths [] ∧
    (r.scanOps,r.readOps,r.originalReadOps,r.finishOps,r.switchOps)=(0,0,0,0,0) := physicalUnitPieceWith_closed hk (SharpUnitMethod.run hn hm hk method) g adm closed

theorem physicalUnitPiece_live (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (live : rewardUnits (ReserveCore.tails g.den g.paths)≠0) :
    let r := physicalUnitPiece hn hm hk method g adm
    let rows := unitRows g
    let child := SharpUnitMethod.run hn hm hk method _ _ (piece_four_spec g adm).1
    let start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
    let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    r.answer=old.1 ∧ (r.scanOps,r.readOps,r.originalReadOps,r.finishOps)=(child.scanOps,child.readOps,old.2,child.finishOps) := physicalUnitPieceWith_live hk (SharpUnitMethod.run hn hm hk method) g adm live

theorem switch_piece_bound (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let C := LaneClass.count n m
    let D := childDimension G
    (physicalUnitPiece hn hm hk method g adm).switchOps ≤
      (16*C+64)*D^3+(180*(C+1)^2+1500)*D^2+40*(k+1)*D^2 := switch_piece_with_bound hk (SharpUnitMethod.run hn hm hk method) g adm

theorem switch_cone_bound {p : ℕ} {c : Fin G.nE→ℕ} (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (method : SharpUnitMethod.Method hn hm k) {S : CapacityRays.Start G c l p}
    (r : CapacityRays.ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (r.pieces.map fun w => (physicalUnitPiece hn hm hk method w.piece adm).switchOps).sum ≤
      switchCoefficient k*N^4*L^10 := switch_cone_with_bound hk (SharpUnitMethod.run hn hm hk method) r adm

end Multiflow.DoubleClique.GeneratorChannels
