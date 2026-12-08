import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun

/-! Use one cached cone run in the ordinary grid solver. Every retained
column invokes the same physical child solver as the full frame loop. -/
namespace Multiflow.DoubleClique.CapacityRays
open GeneratorAssembly GeneratorCore
open private column from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueFrameSolver
variable {n m k p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
variable {S : Start G c l p}

def ConeRun.solve (r : ConeRun S) (method : FrameSolver.PieceMethod G l k) : Counts G :=
  r.pieces.flatMap fun w => multiply w.copies (method w.piece).val

theorem ConeRun.solve_eq (r : ConeRun S) (method : FrameSolver.PieceMethod G l k) :
    r.solve method = FrameSolver.solveBy S method := by
  let row (i : Fin p) := if h : 0<S.run.b i then multiply (FrameSolver.copies S i) (method (FrameSolver.piece S i h)).val else []
  have emitted (w : WeightedPiece S) : multiply w.copies (method w.piece).val = row w.index := by
    simp only [row,dif_pos w.positive,w.copies_eq]
    exact congrArg (multiply _) (congrArg (fun g => (method g).val) w.piece_eq)
  have filter (xs : List (Fin p)) : (xs.filter (fun i => decide (0<S.run.b i))).flatMap row = xs.flatMap row := by
    induction xs with
    | nil => rfl
    | cons i xs ih => by_cases h : 0<S.run.b i <;> simp [h,ih,row]
  have material (xs : List (Fin p)) : assemble k (xs.map (column S method)) = xs.flatMap row := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons,assemble,List.flatMap_cons,ih,column,multiply,List.map_nil,List.nil_append]
      by_cases h : 0<S.run.b i <;> simp [h,row,multiply]
  calc
    _ = (r.pieces.map WeightedPiece.index).flatMap row := by simp only [ConeRun.solve,List.flatMap_map,Function.comp_def,emitted]
    _ = (List.finRange p).flatMap row := by rw [r.indices,filter]
    _ = _ := by rw [←material,FrameSolver.solveBy,List.ofFn_eq_map]

theorem ConeRun.solve_correct (r : ConeRun S) (method : FrameSolver.PieceMethod G l k)
    (adm : Admissible G l) (hk : 0<k) : Optimal G c (interpret k (r.solve method)) ∧ OnGrid k (interpret k (r.solve method)) := by
  rw [r.solve_eq]; exact FrameSolver.solveBy_correct S adm hk method

end Multiflow.DoubleClique.CapacityRays
