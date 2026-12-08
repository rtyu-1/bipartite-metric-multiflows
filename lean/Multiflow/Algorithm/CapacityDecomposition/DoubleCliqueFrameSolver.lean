import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityFrame
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore

/-! From a physical parity frame to optimal grid paths. Only columns with
positive integral multiplicity invoke the bounded solver. Copies are written
as path counts, so a large input capacity does not duplicate a route list. -/
namespace Multiflow.DoubleClique.FrameSolver

open GeneratorAssembly CapacityRays GeneratorCore RawPaths
variable {n m p k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

def piece (S : Start G c l p) (i : Fin p) (pos : 0 < S.run.b i) : Piece G l where
  capacity := S.capacity i
  euler := S.euler i
  rays := S.rows i
  sparse := by simpa [Start.rows] using S.width
  nonnegative := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact S.run.rays_nn i j
  represented_eq := S.represented i
  tight := by
    intro z hz h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact S.tight j (S.no_dummy i j pos h)

/-- Read an exact integer after descent has reached a unimodular frame. -/
def copies (S : Start G c l p) (i : Fin p) := (S.run.b i).num.toNat

theorem copies_eq (S : Start G c l p) (i : Fin p) : (copies S i : ℚ) = S.run.b i := by
  obtain ⟨a,eq⟩ := S.multiplicity_integral i
  simp [copies,eq]

/-- A generator carries its physical capacities and its sparse rational
support, both of which a graph reduction can use to build its child. -/
abbrev PieceMethod (G : Network n m) (l : Fin G.nE → ℝ) (k : ℕ) :=
  (g : Piece G l) → {rows : Counts G // Optimal G g.capacity (interpret k rows) ∧ OnGrid k (interpret k rows)}

/-- One generator call for each positive coefficient. -/
private def column (S : Start G c l p) (method : PieceMethod G l k) (i : Fin p) : Generator G where
  copies := copies S i
  reserved := []
  capacity := S.capacity i
  tail := []
  solution := if h : 0 < S.run.b i then (method (piece S i h)).val else []

def solveBy (S : Start G c l p) (method : PieceMethod G l k) : Counts G :=
  assemble k (List.ofFn (column S method))

private theorem capacity_sum (S : Start G c l p) (e : Fin G.nE) :
    (∑ i, (copies S i : ℝ) * (S.capacity i e : ℝ)) = (c e : ℝ) := by
  have h := S.recombine e
  simp_rw [←copies_eq] at h
  exact_mod_cast h

private theorem weighted_load (S : Start G c l p) (method : PieceMethod G l k) (e : Fin G.nE) (i : Fin p) :
    (copies S i : ℝ) * load (interpret k (column S method i).solution) e ≤
    (copies S i : ℝ) * S.capacity i e := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases h : 0 < S.run.b i
  · simpa [column,h,piece] using ((method (piece S i h)).property.1.1.2 e)
  · simp [column,h,interpret,load]

private theorem weighted_value (S : Start G c l p) (adm : Admissible G l)
    (method : PieceMethod G l k) (i : Fin p) :
    (copies S i : ℝ) * value (interpret k (column S method i).solution) =
    (copies S i : ℝ) * dualCost G (S.capacity i) l := by
  by_cases h : 0 < S.run.b i
  · let g := piece S i h
    have a := (method g).property.1
    have b := g.optimal adm
    have eq := (b.1.2 _ a.1).antisymm (a.2 _ b.1.1)
    simp only [column, dif_pos h]
    exact congrArg ((copies S i : ℝ) * ·) (eq.trans b.2)
  · have zero := le_antisymm (le_of_not_gt h) (S.run.nonnegative i)
    have co : copies S i = 0 := by exact_mod_cast (copies_eq S i).trans zero
    simp [co]

/-- All fractions and both objective equalities use original edge IDs and the
same admissible dual. Only positive coefficients invoke the generator method. -/
theorem solveBy_correct (S : Start G c l p) (adm : Admissible G l) (hk : 0 < k)
    (method : PieceMethod G l k) :
    Optimal G c (interpret k (solveBy S method)) ∧ OnGrid k (interpret k (solveBy S method)) := by
  refine ⟨optimal_of_dual adm ⟨nonneg_interpret _ _,fun e => ?_⟩ ?_,grid_interpret _ hk _⟩
  · unfold solveBy
    rw [load_assemble _ hk,List.map_ofFn,Fin.sum_ofFn,←capacity_sum S e]
    simpa only [Function.comp_apply,column,interpret,load,List.map_nil,List.sum_nil,zero_add] using
      (Finset.sum_le_sum (fun i _ => weighted_load S method e i))
  · unfold solveBy
    rw [value_assemble _ hk,List.map_ofFn,Fin.sum_ofFn]
    calc
      _ = ∑ i, (copies S i : ℝ) * dualCost G (S.capacity i) l := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Function.comp_apply,column,interpret,value,List.map_nil,List.sum_nil,zero_add] using
          weighted_value S adm method i
      _ = dualCost G c l := by
        unfold dualCost
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [← capacity_sum S e,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- The bounded-capacity adapter remains available to existing callers. -/
def solve (S : Start G c l p) (adm : Admissible G l) (hk : 0 < k)
    (leaf : BoundedSolver G k) : Counts G :=
  solveBy S fun g => g.solve adm k hk leaf

theorem solve_correct (S : Start G c l p) (adm : Admissible G l) (hk : 0 < k)
    (leaf : BoundedSolver G k) :
    Optimal G c (interpret k (solve S adm hk leaf)) ∧ OnGrid k (interpret k (solve S adm hk leaf)) :=
  solveBy_correct S adm hk _

end Multiflow.DoubleClique.FrameSolver
