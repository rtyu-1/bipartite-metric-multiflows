import Multiflow.Complexity.Recursion.DoubleCliqueFrameReturnedRows
import Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginalRates

/-! Bound the returned physical rows after reading each bounded unit solver,
then multiplying the counts and concatenating all solved generators. -/
namespace Multiflow.DoubleClique.GeneratorReturnedRows

open GeneratorAssembly GeneratorCore CapacityRays Island RawPaths GeneratorChannels
open private ClassifiedOriginal.pieceWith ClassifiedOriginal.unitSolver ClassifiedOriginal.assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private SparseCapacityReduction.admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction

variable {n m p k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

/-- The measured reader on a physical generator returns a reserved integer
part and a feasible table on precisely its bounded residual capacity. -/
theorem physical_rows (g : Piece G l) (adm : Admissible G l) (hk : 0<k) (solver : FourSolver n m k) :
    (positiveCounts (physicalUnitPieceWith hk solver g adm).answer.val).length ≤ (1+2*k)*G.nE := by
  by_cases zero : rewardUnits (ReserveCore.tails g.den g.paths)=0
  · rw [(physicalUnitPieceWith_closed hk solver g adm zero).1]
    have raw : (ReserveCore.restore g.den k g.paths []).length ≤ G.nE := by
      simpa [ReserveCore.restore,ReserveCore.whole,multiply] using path_count g
    exact (List.length_filter_le ..).trans (raw.trans (by rw [Nat.add_mul,Nat.one_mul]; omega))
  · let pos := commonDen_pos (rationalStock g.rays)
    let rs := unitRows g
    let ch := solver _ _ (piece_four_spec g adm).1
    let back := StockLanes.recoverCompact _ rs (positiveCounts ch.answer.val)
    let ps := positiveCounts back
    have ok := StockLanes.recoverCompact_optimal _ rs g.den pos (piece_compressed_euler G g adm)
      (unitRows_optimal g adm) (positiveCounts ch.answer.val) (positiveCounts_optimal ch.answer.property)
    have fit := (readCompressed_feasible G g.den g.paths g.parity pos ps (positiveCounts_optimal ok.1).1).1
    rw [(physicalUnitPieceWith_live hk solver g adm zero).1]
    exact restored_rows g adm hk (readCompressedCounts G g.den g.paths g.parity ps) fit

private theorem join_rows {α : Type*} (xs : List α) (weight : α → ℕ) (stock : α → Counts G)
    (B : ℕ) (room : ∀ z∈xs, (positiveCounts (stock z)).length≤B) :
    (WeightedOutput.join weight stock xs).1.length ≤ xs.length*B := by
  rw [(WeightedOutput.join_spec weight stock xs).1]
  induction xs with
  | nil => simp [positiveCounts]
  | cons x xs ih =>
    have here := (scale_count (weight x) (stock x)).trans (room x List.mem_cons_self)
    have later := ih (fun z hz => room z (List.mem_cons_of_mem x hz))
    simp only [List.flatMap_cons,add_count,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add here later).trans_eq (Nat.add_comm ..)

theorem sharp_assembled (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    (ConeTagGrid.assemble hn hm hk leaf r adm).answer.val.length ≤ (1+2*k)*G.nE^2 := by
  let table := ConeTagGrid.entries hn hm hk leaf r adm
  have bounds := join_rows table (fun w => w.1) (fun w => w.2.1) ((1+2*k)*G.nE) (by
    intro w mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact physical_rows u.piece adm hk (SharpUnitMethod.run hn hm hk leaf))
  have count : table.length≤G.nE := by simpa only [table,ConeTagGrid.entries,List.length_map] using r.size S
  exact bounds.trans ((Nat.mul_le_mul_right _ count).trans_eq (by ring))

theorem sharp_fallback (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (a : CapacityReduction.Fractional G) (ok : a.check c=true) :
    (ConeTagGrid.solveEuler hn hm hk leaf c eu a ok).answer.val.length ≤ (1+2*k)*G.nE^2 := by
  exact sharp_assembled hn hm hk leaf (SparseCapacityReduction.prepareCone c eu a ok).generators (SparseCapacityReduction.admissible a ok)

theorem charged_assembled (solve : ClassifiedOriginal.UnitMethod n m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) :
    (ClassifiedOriginal.assembleWith solve r adm).answer.val.length ≤ 5*G.nE^2 := by
  let table := r.pieces.map fun w =>
    let a := ClassifiedOriginal.pieceWith solve w.piece adm
    (w.copies,a.answer.val,a.unitOps,a.originalReadOps,a.switchOps,a.generatorPrepOps)
  have bounds := join_rows table (fun w => w.1) (fun w => w.2.1) (5*G.nE) (by
    intro w mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact physical_rows u.piece adm (by decide : 0<2) (ClassifiedOriginal.unitSolver solve))
  have count : table.length≤G.nE := by simpa only [table,List.length_map] using r.size S
  exact bounds.trans ((Nat.mul_le_mul_right _ count).trans_eq (by ring))

end Multiflow.DoubleClique.GeneratorReturnedRows
