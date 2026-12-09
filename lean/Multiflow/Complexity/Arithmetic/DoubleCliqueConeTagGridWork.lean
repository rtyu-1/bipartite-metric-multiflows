import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeTagGrid
import Multiflow.Complexity.Arithmetic.DoubleCliquePreparedConeWork

/-! Aggregate the two recorded costs of the path-producing recursion on the
actual sparse cone. Each nonzero generator contributes one report independently
of its integer multiplicity. -/
namespace Multiflow.DoubleClique.ConeTagGrid
open private pieceSpec from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeTagGrid
open Island CapacityRays GeneratorChannels GeneratorAssembly SparseCapacityReduction
open private dims from Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
variable {n m k p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem piece_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let D := 6*(2*childDimension G)
    let r := piece hn hm hk leaf g adm
    r.scanOps ≤ FrozenBatchRate.driverBudget D ∧ r.readOps ≤ (SharpUnitMethod.factor leaf*(k+1))*D^3 := by
  let H := FourGraph G g (unitRows g)
  have size := piece_child_dimension g adm
  change 2+H.nV+H.nE ≤ childDimension G at size
  have fits : 1+H.nV+11*H.nE ≤ 6*(2*childDimension G) := by omega
  simp only [piece_eq,pieceSpec]
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact SharpUnitMethod.run_work hn hm hk leaf _ _ _ fits

/-- Sum the scalar probes and both physical inverse-edit readers used to
produce this very answer. The leaf solver and other assembly costs are separate. -/
theorem assemble_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    let result := assemble (S:=S) hn hm hk leaf r adm
    result.scanOps ≤ FrozenBatchRate.coefficient*N^4*(N.sqrt+1)*L^11 ∧
    result.readOps ≤ (SharpUnitMethod.factor leaf*(k+1))*39984^3*N^4*L^6 := by
  let D := 6*(2*childDimension G)
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let scan := fun (w : WeightedPiece S) => (piece hn hm hk leaf w.piece adm).scanOps
  let read := fun (w : WeightedPiece S) => (piece hn hm hk leaf w.piece adm).readOps
  have total (xs : List (WeightedPiece S)) :
      (xs.map scan).sum ≤ xs.length*FrozenBatchRate.driverBudget D ∧
      (xs.map read).sum ≤ xs.length*((SharpUnitMethod.factor leaf*(k+1))*D^3) := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      obtain ⟨sc,rd⟩ := piece_work hn hm hk leaf w.piece adm
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul xs.length,Nat.succ_mul xs.length]
      exact ⟨(Nat.add_le_add sc ih.1).trans_eq (Nat.add_comm ..),
        (Nat.add_le_add rd ih.2).trans_eq (Nat.add_comm ..)⟩
  obtain ⟨sc,rd⟩ := total r.pieces
  have width := r.size S
  have edges : G.nE≤N := by dsimp [N,inputSize]; omega
  have dim : D≤39984*N*L^2 := (Nat.mul_le_mul_left 6 (dims G).1).trans_eq (by dsimp [D,N,L]; ring)
  simp only [assemble,entries,List.map_map,Function.comp_def]
  refine ⟨(sc.trans (Nat.mul_le_mul_right _ width)).trans (FrozenBatchRate.cone_budget G),
    rd.trans ?_⟩
  exact (Nat.mul_le_mul (width.trans edges)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 3))).trans_eq (by dsimp only [N,L]; ring)

/-- All final original-edge reads, including the actual simplification of
the expanded walks, over exactly the paths produced by the edited children. -/
theorem original_reads (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let s := 1+G.nV+G.nE
    (assemble (S:=S) hn hm hk leaf r adm).originalReadOps ≤ 64*(k+1)*s^3*(1+Nat.clog 2 s) := by
  let fee := fun (w : WeightedPiece S) => (piece hn hm hk leaf w.piece adm).originalReadOps
  have each (w : WeightedPiece S) : fee w ≤ ConeReadVolume.pieceBudget G k := by
    unfold fee
    rw [piece_eq]
    unfold pieceSpec
    dsimp only
    split
    · exact Nat.zero_le _
    · have ok := forwardCounts_spec G w.piece.den w.piece.paths w.piece.parity (GeneratorCore.commonDen_pos _)
      exact physicalPieceRead_work w.piece adm hk (unitRows w.piece) _ ok.1 ok.2.2
  have sum (xs : List (WeightedPiece S)) : (xs.map fee).sum ≤ xs.length*ConeReadVolume.pieceBudget G k := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (each w) ih).trans_eq (Nat.add_comm ..)
  change ((entries hn hm hk leaf r adm).map _).sum ≤ _
  simp only [entries,List.map_map,Function.comp_def]
  exact (sum r.pieces).trans ((Nat.mul_le_mul_right _ (r.size S)).trans (ConeReadVolume.total_piece_budget G k))

set_option maxHeartbeats 1600000 in
/-- Costs returned by the final compact solver of each actual generator. -/
theorem assemble_finish (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    (assemble (S:=S) hn hm hk leaf r adm).finishOps ≤
      (2+FrozenBatchRate.blockFactor)*(FrozenBatchRate.coefficient*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11) := by
  let D := 6*(2*childDimension G)
  let factor := 2+FrozenBatchRate.blockFactor
  let fee := fun (w : WeightedPiece S) => (piece hn hm hk leaf w.piece adm).finishOps
  have each (w : WeightedPiece S) : fee w ≤ factor*FrozenBatchRate.driverBudget D := by
    let H := FourGraph G w.piece (unitRows w.piece)
    have size := piece_child_dimension w.piece adm
    change 2+H.nV+H.nE≤childDimension G at size
    unfold fee
    rw [piece_eq]
    unfold pieceSpec
    dsimp only
    split
    · exact Nat.zero_le _
    · exact SharpUnitMethod.run_finish hn hm hk leaf H _ _ (by dsimp only [D]; omega)
  have total (xs : List (WeightedPiece S)) : (xs.map fee).sum ≤ xs.length*(factor*FrozenBatchRate.driverBudget D) := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (each w) ih).trans_eq (Nat.add_comm ..)
  change ((entries hn hm hk leaf r adm).map _).sum≤_
  simp only [entries,List.map_map,Function.comp_def]
  exact ((total r.pieces).trans (Nat.mul_le_mul_right _ (r.size S))).trans
    ((by ring : G.nE*(factor*FrozenBatchRate.driverBudget D)=factor*(G.nE*FrozenBatchRate.driverBudget D)) ▸
      Nat.mul_le_mul_left factor (FrozenBatchRate.cone_budget G))

theorem assemble_switch (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    (assemble (S:=S) hn hm hk method r adm).switchOps ≤ switchCoefficient k*N^4*(1+Nat.clog 2 N)^10 := by
  change ((entries hn hm hk method r adm).map _).sum ≤ _
  simp only [entries,List.map_map,Function.comp_def]
  exact switch_cone_bound hn hm hk method r adm

end Multiflow.DoubleClique.ConeTagGrid
