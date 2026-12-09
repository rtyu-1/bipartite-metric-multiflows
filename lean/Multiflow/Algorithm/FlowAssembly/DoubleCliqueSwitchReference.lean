import Multiflow.Complexity.Recursion.DoubleCliqueSwitchPieceWork
import Multiflow.Complexity.Registers.DoubleCliquePhysicalPieceRead
import Multiflow.Algorithm.Certificates.DoubleCliqueSharpUnitMethod

/-! Reference result for the four-regular solve and its two physical inverse
projections. The generator preprocessor proves equality of all original
fields of the public execution against this specification. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly Island AlgorithmArithmeticSparse RawPaths StockLanes SparseTurns.SwitchGraph
variable {n m k : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}

structure PhysicalSwitchResult (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  answer : {ps : Counts G // Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)}
  scanOps : ℕ
  readOps : ℕ
  originalReadOps : ℕ
  finishOps : ℕ
  switchOps : ℕ

abbrev FourSolver (n m k : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) → UnitFour H d → SharpUnitMethod.Result H d k

private def livePiece (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : PhysicalSwitchResult G g.capacity k := by
  let forward := unitRowsWithSearchWork g
  let rows := forward.value
  let R := ResidualUnit G g
  let turns := rowsWithWork R rows
  let T := turns.value
  let frame := SwitchFrame.prepare R T
  let child := frame.value.run (β:=fun H d => UnitFour H d → SharpUnitMethod.Result H d k) R T solver
    (piece_four_spec g adm).1
  let clean := positiveCounts child.answer.val
  let down := recoverRowsWithWork R rows T rfl frame.value.switchSize frame.value.switchSize_eq clean
  let read := readCompressedWithWork G g.den g.paths g.parity (positiveCounts down.value)
  have start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
  have output : down.value=recoverCompact R rows clean := by
    dsimp only [down]
    rw [recoverRows_at_width]
    exact recoverCompactWithWork_eq R rows clean
  let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
  have rev : ReserveCore.restore g.den k g.paths read.1=old.1.val := by
    change ReserveCore.restore g.den k g.paths (readCompressedWithWork G g.den g.paths g.parity (positiveCounts down.value)).1=_
    rw [output];rfl
  exact ⟨⟨ReserveCore.restore g.den k g.paths read.1,rev ▸ old.1.property⟩,child.scanOps,child.readOps,read.2,child.finishOps,
    forward.ops+turns.ops+frame.ops+down.ops⟩

def switchPieceRef (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : PhysicalSwitchResult G g.capacity k := by
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  if zero : rewardUnits (ReserveCore.tails g.den g.paths)=0 then
    have best : Optimal G g.residual (interpret k ([] : Counts G)) := by
      refine ⟨⟨by simp [interpret],by simp [interpret,load]⟩, fun F fit => ?_⟩
      have h := (g.residual_spec adm).1.2 F fit
      rw [value_interpret,zero,Nat.cast_zero,zero_div] at h
      simpa [interpret,value] using h
    exact ⟨⟨ReserveCore.restore g.den k g.paths [],ReserveCore.restore_correct pos hk
      (g.optimal adm).1 g.parity (fun _ => rfl) best⟩,0,0,0,0,0⟩
  else exact livePiece hk solver g adm

theorem switchPieceRef_closed (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (closed : rewardUnits (ReserveCore.tails g.den g.paths)=0) :
    let r := switchPieceRef hk solver g adm
    r.answer.val=ReserveCore.restore g.den k g.paths [] ∧
    (r.scanOps,r.readOps,r.originalReadOps,r.finishOps,r.switchOps)=(0,0,0,0,0) := by
  simp only [switchPieceRef,dif_pos closed,true_and]

theorem switchPieceRef_live (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) (live : rewardUnits (ReserveCore.tails g.den g.paths)≠0) :
    let r := switchPieceRef hk solver g adm
    let rows := unitRows g
    let child := solver _ _ (piece_four_spec g adm).1
    let start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
    let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    r.answer=old.1 ∧ (r.scanOps,r.readOps,r.originalReadOps,r.finishOps)=(child.scanOps,child.readOps,old.2,child.finishOps) := by
  let rows := unitRows g
  let child := solver _ _ (piece_four_spec g adm).1
  let start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
  have ret := recoverCompactWithWork_eq (ResidualUnit G g) rows (positiveCounts child.answer.val)
  simp only [switchPieceRef,dif_neg live,livePiece,SwitchFrame.Prepared.run_eq,SwitchFrame.Prepared.switchSize_eq]
  change _ ∧ (_,_,_,_)=(_,_,_,_)
  constructor
  · apply Subtype.ext
    exact congrArg (fun z => ReserveCore.restore g.den k g.paths
      (readCompressedWithWork G g.den g.paths g.parity (positiveCounts z)).1) ret
  · exact congrArg (fun z => (child.scanOps,child.readOps,
      (readCompressedWithWork G g.den g.paths g.parity (positiveCounts z)).2,child.finishOps)) ret

/-- All new switch fees on the actual generator, including the support
searches that produce its forward rational rows. -/
theorem switch_ref_bound (hk : 0<k) (solver : FourSolver n m k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let C := LaneClass.count n m
    let D := childDimension G
    (switchPieceRef hk solver g adm).switchOps ≤
      (16*C+64)*D^3+(180*(C+1)^2+1500)*D^2+40*(k+1)*D^2 := by
  by_cases z : rewardUnits (ReserveCore.tails g.den g.paths)=0
  · simp only [switchPieceRef,dif_pos z,Nat.zero_le]
  · let solve := solver
    let child := solve _ _ (piece_four_spec g adm).1
    let clean := positiveCounts child.answer.val
    obtain ⟨build,down⟩ := piece_bounds (β:=fun H d => UnitFour H d → SharpUnitMethod.Result H d k)
      g adm hk solve clean (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
      (positiveCounts_optimal child.answer.property).1
    simp only [switchPieceRef,dif_neg z,livePiece,SwitchFrame.Prepared.run_eq,SwitchFrame.Prepared.switchSize_eq]
    exact Nat.add_le_add build down

def switchCoefficient (k : ℕ) := (4096+40*(k+1))*49*3332^3

/-- Sum by generator support, using a single switch solve for every
positive coefficient regardless of its arithmetic magnitude. -/
theorem switch_cone_ref_bound {p : ℕ} {c : Fin G.nE→ℕ} (hk : 0<k) (solver : FourSolver n m k) {S : CapacityRays.Start G c l p}
    (r : CapacityRays.ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (r.pieces.map fun w => (switchPieceRef hk solver w.piece adm).switchOps).sum ≤
      switchCoefficient k*N^4*L^10 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let C := LaneClass.count n m
  let D := childDimension G
  have np : 1≤N := by dsimp [N,inputSize];omega
  have lp : 1≤L := by dsimp [L];omega
  have logs : N.log2+1≤L := by rw [Nat.log2_eq_log_two];dsimp [L];have := Nat.log_le_clog 2 N;omega
  have cfit : C+1≤7*L := by have h := classCount_le_log (G:=G);change C≤6*(N.log2+1) at h;omega
  have dpos : 1≤D := by change 0<D;dsimp [D,childDimension];positivity
  have dim : D≤3332*N*L^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logs 2)
  have sq : 1≤(C+1)^2 := Nat.one_le_pow _ _ (by omega)
  have cSq : C≤(C+1)^2 := by nlinarith only [Nat.zero_le (C*C)]
  have dd : D^2≤D^3 := Nat.pow_le_pow_right dpos (by decide : 2≤3)
  have mul : D^3≤(C+1)^2*D^3 := Nat.le_mul_of_pos_left _ sq
  let B := (4096+40*(k+1))*(C+1)^2*D^3
  have per (w : CapacityRays.WeightedPiece S) : (switchPieceRef hk solver w.piece adm).switchOps≤B := by
    apply (switch_ref_bound hk solver w.piece adm).trans
    have a := Nat.mul_le_mul_right (D^3) (Nat.mul_le_mul_left 16 cSq)
    have b := Nat.mul_le_mul_left (180*(C+1)^2+1500) dd
    have c := Nat.mul_le_mul_left (40*(k+1)) (dd.trans mul)
    dsimp only [B]
    nlinarith only [a,b,c,Nat.mul_le_mul_left 1500 mul,Nat.mul_le_mul_left 64 mul,Nat.zero_le ((C+1)^2*D^3)]
  have add (xs : List (CapacityRays.WeightedPiece S)) :
      (xs.map fun w => (switchPieceRef hk solver w.piece adm).switchOps).sum≤xs.length*B := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (per w) ih).trans_eq (Nat.add_comm ..)
  have e : r.pieces.length≤N := (r.size S).trans (by dsimp [N,inputSize];omega)
  have factors := Nat.mul_le_mul (Nat.mul_le_mul_left (4096+40*(k+1)) (Nat.pow_le_pow_left cfit 2))
    (Nat.pow_le_pow_left dim 3)
  have total := (add r.pieces).trans (Nat.mul_le_mul e factors)
  have high : L^8≤L^10 := Nat.pow_le_pow_right lp (by decide)
  exact total.trans ((by unfold switchCoefficient;ring : N*((4096+40*(k+1))*(7*L)^2*(3332*N*L^2)^3)=
    switchCoefficient k*N^4*L^8).le.trans (Nat.mul_le_mul_left _ high))


end Multiflow.DoubleClique.GeneratorChannels
