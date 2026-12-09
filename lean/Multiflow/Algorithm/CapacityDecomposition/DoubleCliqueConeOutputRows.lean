import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeTagGrid
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! Final row counts and arithmetic for copying generator coefficients,
returning the reserved integer paths, and discarding zero output rows. -/
namespace Multiflow.DoubleClique.ConeTagGrid
open private pieceSpec from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeTagGrid
open Island GeneratorAssembly GeneratorChannels CapacityRays RawPaths
open private readCompressedCounts_eq from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private rows_le from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
variable {n m k p : ℕ} {G : Network n m} {l : Fin G.nE→ℝ} {c : Fin G.nE→ℕ}

private theorem bounded_rows (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (hk : 0<k) (ps : Counts G) (positive : ∀ z∈ps,0<z.2)
    (fit : Feasible G g.residual (interpret k ps)) : ps.length ≤ k*(G.nE*(G.nE+1)) := by
  have a := (rows_le ps positive).trans (CornerReadWork.copies_length _)
  rw [CornerReadWork.visits_eq_load hk] at a
  have bound (i : Fin G.nE) : loadUnits ps i≤k*(G.nE+1) := by
    have h := fit.2 i
    rw [load_interpret,div_le_iff₀ (show 0<(k:ℝ) by exact_mod_cast hk)] at h
    have nat : loadUnits ps i ≤ g.residual i*k := by exact_mod_cast h
    exact (nat.trans (Nat.mul_le_mul_right _ ((g.residual_spec adm).2.2.1 i))).trans_eq (Nat.mul_comm _ _)
  exact a.trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)).trans_eq (by simp [Nat.mul_left_comm,Nat.mul_assoc]))

private theorem copied_positive {H : Network n m} (f : Route H→List (Route G)) (ps : Counts H)
    (pos : ∀ z∈ps,0<z.2) : ∀ y∈BoundedReduction.copyCounts f ps,0<y.2 := by
  intro y hy
  obtain ⟨z,hz,inside⟩ := List.mem_flatMap.mp hy
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp inside
  exact pos z hz

def outputBudget (G : Network n m) (k : ℕ) := G.nE+k*(G.nE*(G.nE+1))

theorem piece_rows (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (piece hn hm hk method g adm).answer.val.length ≤ outputBudget G k := by
  have paths : g.paths.length≤G.nE := by simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
    (CapacityRays.stock_count g.rays).trans g.sparse
  rw [piece_eq]
  unfold pieceSpec
  dsimp only
  split
  · simpa [ReserveCore.restore,ReserveCore.whole,multiply,outputBudget] using
      paths.trans (Nat.le_add_right G.nE (k*(G.nE*(G.nE+1))))
  · let rows := unitRows g
    have start := forwardCounts_spec G g.den g.paths g.parity (GeneratorCore.commonDen_pos _)
    let ch := SharpUnitMethod.run hn hm hk method _ _ (piece_four_spec g adm).1
    let back := StockLanes.recoverCompact _ rows (positiveCounts ch.answer.val)
    let ps := positiveCounts back
    have ok := StockLanes.recoverCompact_optimal _ rows g.den (GeneratorCore.commonDen_pos _)
      (piece_compressed_euler G g adm) (unitRows_optimal g adm) (positiveCounts ch.answer.val) (positiveCounts_optimal ch.answer.property)
    have fit := (readCompressed_feasible G g.den g.paths g.parity (GeneratorCore.commonDen_pos _) ps
      (positiveCounts_optimal ok.1).1).1
    have positive : ∀ z∈readCompressedCounts G g.den g.paths g.parity ps,0<z.2 := by
      rw [readCompressedCounts_eq]
      exact copied_positive _ _ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have tail := bounded_rows g adm hk _ positive fit
    change (ReserveCore.restore g.den k g.paths (readCompressedCounts G g.den g.paths g.parity ps)).length≤_
    simpa [outputBudget,ReserveCore.restore,ReserveCore.whole,multiply] using Nat.add_le_add paths tail

theorem assemble_rows (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let table := entries hn hm hk method r adm
    let raw := table.flatMap fun a => multiply a.1 a.2.1
    raw.length≤G.nE*outputBudget G k := by
  have bound (xs : List (WeightedPiece S)) :
      (xs.flatMap fun w => multiply w.copies (piece hn hm hk method w.piece adm).answer.val).length ≤
        xs.length*outputBudget G k := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,multiply,List.length_map]
      exact (Nat.add_le_add (piece_rows hn hm hk method w.piece adm) ih).trans_eq (Nat.add_comm ..)
  simpa only [entries,List.flatMap_map,Function.comp_def] using
    (bound r.pieces).trans (Nat.mul_le_mul_right _ (r.size S))

/-- Count one coefficient multiplication and one positivity test per row,
including rows suppressed in the output. -/
theorem assemble_output_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    (assemble (S:=S) hn hm hk method r adm).outputOps ≤ 2*G.nE*outputBudget G k := by
  let table := entries hn hm hk method r adm
  change (WeightedOutput.join (fun z => z.1) (fun z => z.2.1) table).2 ≤ _
  rw [(WeightedOutput.join_spec _ _ table).2,mul_assoc]
  exact Nat.mul_le_mul_left _ (assemble_rows hn hm hk method r adm)

end Multiflow.DoubleClique.ConeTagGrid
