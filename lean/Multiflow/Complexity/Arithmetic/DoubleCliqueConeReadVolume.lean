import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedPiece
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeSolve

/-! Total cost of the final physical readback across the positive pieces
of one cached cone run. The bill counts the actual compressed-edge reader
and excludes graph preparation, the child solver, and switch readback. -/
namespace Multiflow.DoubleClique.ConeReadVolume
open GeneratorAssembly GeneratorChannels CapacityRays RawPaths
variable {n m K p : ℕ} {G : Network n m} {l : Fin G.nE → ℝ}
variable (g : GeneratorCore.Piece G l) (adm : Admissible G l) (solver : BoundedReduction.UnitSolver n m K)

/-- The two filtering operations in the live branch of the ordinary solver
are performed on opposite sides of the switch-graph projection. -/
private def recovered : Counts (ResidualUnit G g) :=
  let rows := unitRows g
  let child := solver (FourGraph G g rows) (FourCap G g rows) (piece_four_spec g adm).1
  StockLanes.recoverCompact _ rows (positiveCounts child.val)

private theorem recovered_fits :
    Feasible _ (fun _ => 1) (interpret K (recovered g adm solver)) := by
  let rows := unitRows g
  let child := solver (FourGraph G g rows) (FourCap G g rows) (piece_four_spec g adm).1
  exact ((StockLanes.recoverCompact_optimal _ rows g.den (GeneratorCore.commonDen_pos _)
    (piece_compressed_euler G g adm) (unitRows_optimal g adm) (positiveCounts child.val)
    (positiveCounts_optimal child.property)).1).1

/-- Return precisely the original-frame rows and count only the final
physical read. Closed tails perform no read and incur zero charge. -/
def pieceRead : Counts G × ℕ :=
  if rewardUnits (ReserveCore.tails g.den g.paths) = 0 then (ReserveCore.restore g.den K g.paths [],0)
  else
    let read := readCompressedWithWork G g.den g.paths g.parity (positiveCounts (recovered g adm solver))
    (ReserveCore.restore g.den K g.paths read.1,read.2)

theorem pieceRead_rows (hk : 0<K) :
    (pieceRead g adm solver).1 = (solvePiece g adm K hk solver).val := by
  by_cases h : rewardUnits (ReserveCore.tails g.den g.paths) = 0
  · simp only [pieceRead,solvePiece,h,if_true,dif_pos]
  · simp only [pieceRead,solvePiece,h,if_false,dif_neg]
    rfl

private def physicalVolume : ℕ :=
  if rewardUnits (ReserveCore.tails g.den g.paths) = 0 then 0
  else (expandedSteps G g.den g.paths g.parity (positiveCounts (recovered g adm solver))).length

/-- Maximum final-read work on one generator, before aggregating the actual pieces. -/
def pieceBudget (G : Network n m) (K : ℕ) : ℕ :=
  G.nV*(n+m)+(G.nV+2)*(K*((4*LaneClass.count n m+2)*G.nE))+3*(K*(G.nE*(G.nE+1)))

private theorem piece_bill (hk : 0<K) :
    (pieceRead g adm solver).2 ≤ pieceBudget G K ∧ physicalVolume g adm solver ≤ K*(G.nE*(G.nE+1)) := by
  by_cases h : rewardUnits (ReserveCore.tails g.den g.paths) = 0
  · simp [pieceRead,physicalVolume,h]
  · simp only [pieceRead,physicalVolume,h,if_false]
    exact ⟨piece_read_work G g adm hk _ (recovered_fits g adm solver),
      piece_expanded_length G g adm hk _ (recovered_fits g adm solver)⟩

variable {c : Fin G.nE → ℕ} {S : Start G c l p} (r : ConeRun S)

/-- One execution per retained cone piece. The multiplicity is applied
to its path numerators after its readback. -/
def coneRead : Counts G × ℕ :=
  let runs := r.pieces.map fun w =>
    let a := pieceRead w.piece adm solver
    (multiply w.copies a.1,a.2)
  (runs.flatMap Prod.fst,(runs.map Prod.snd).sum)

theorem coneRead_rows (hk : 0<K) :
    (coneRead adm solver r).1=r.solve (fun g => solvePiece g adm K hk solver) := by
  simp only [coneRead,ConeRun.solve,List.flatMap_map,pieceRead_rows _ _ _ hk]

def coneVolume : ℕ := (r.pieces.map fun w => physicalVolume w.piece adm solver).sum

private theorem sum_le {α : Type*} (xs : List α) (f : α→ℕ) (B : ℕ) (bound : ∀ a, f a≤B) :
    (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*B)]
    exact Nat.add_le_add (bound x) ih

/-- An actual cone run has at most E retained pieces; integral tails
are charged zero. Each child answer is supplied by the ordinary solver. -/
theorem coneRead_bounds (hk : 0<K) :
    (coneRead adm solver r).2 ≤ G.nE*pieceBudget G K ∧
      coneVolume adm solver r ≤ K*G.nE^2*(G.nE+1) := by
  constructor
  · simp only [coneRead,List.map_map,Function.comp_def]
    exact (sum_le r.pieces _ _ (fun w => (piece_bill w.piece adm solver hk).1)).trans
      (Nat.mul_le_mul_right _ (r.size S))
  · apply (sum_le r.pieces _ _ (fun w => (piece_bill w.piece adm solver hk).2)).trans
    exact (Nat.mul_le_mul_right _ (r.size S)).trans_eq (by ring)

/-- Numerical bound shared by physical readers with different four-valent solvers. -/
theorem total_piece_budget (G : Network n m) (K : ℕ) :
    let s := 1+G.nV+G.nE
    G.nE*pieceBudget G K ≤ 64*(K+1)*s^3*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have ep : G.nE≤s := by dsimp [s];omega
  have e1 : G.nE+1≤s := by dsimp [s];omega
  have vp : G.nV≤s := by dsimp [s];omega
  have v2 : G.nV+2≤2*s := by dsimp [s];omega
  have term : n+m≤G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have lg {z : ℕ} (h : z≤s) : z.log2≤Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have ln := lg (z:=n) (by omega)
  have lm := lg (z:=m) (by omega)
  have cls : LaneClass.count n m ≤ 6*L := by dsimp [LaneClass.count,OptimizedPricing.SparseNewton.k,L];omega
  have lp : 0<L := by dsimp [L];omega
  have width : 4*LaneClass.count n m+2≤26*L := by omega
  have per : pieceBudget G K ≤ s*s+2*s*(K*(26*L*s))+3*(K*(s*s)) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul vp (term.trans vp))
      (Nat.mul_le_mul v2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul width ep))))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ep e1)))
  apply (Nat.mul_le_mul ep per).trans
  change s*(s*s+2*s*(K*(26*L*s))+3*(K*(s*s))) ≤ 64*(K+1)*s^3*L
  have base : s^3≤s^3*L := Nat.le_mul_of_pos_right _ lp
  have scaled := Nat.mul_le_mul_left K base
  nlinarith only [base,scaled,Nat.zero_le (K*s^3*L),Nat.zero_le (s^3*L)]

/-- For a fixed target grid the actual final physical reads of the cone
occupy cubic arithmetic up to one terminal-class logarithm. -/
theorem coneRead_work (hk : 0<K) :
    let s := 1+G.nV+G.nE
    (coneRead adm solver r).2 ≤ 64*(K+1)*s^3*(1+Nat.clog 2 s) := by
  exact (coneRead_bounds adm solver r hk).1.trans (total_piece_budget G K)

end Multiflow.DoubleClique.ConeReadVolume
