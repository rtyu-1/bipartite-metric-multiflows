import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverRows
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! Size of the capped LP passed to the common-threshold matrix solver. Each
candidate adds one column and three rows with one, one and two signed entries.
A repeated coordinate in an old row counts once per stored entry, as it does in
the sparse product counter. -/
namespace Multiflow.DoubleClique.ConstantCover

open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton
open private Multiflow.DoubleClique.ConstantCover.liftRow Multiflow.DoubleClique.ConstantCover.extra
  from Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverRows
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
variable {n m : ℕ} {G : Network n m}

def storedEntries {d : ℕ} (rs : List (Constraint d)) : ℕ := (rs.map fun row => row.terms.length).sum

private theorem stored_append {d : ℕ} (a b : List (Constraint d)) :
    storedEntries (a++b) = storedEntries a+storedEntries b := by simp [storedEntries]

theorem matrix_entries (U : Finset (Fin G.nE)) :
    storedEntries (matrix U) = storedEntries (rows G)+4*U.card := by
  have extra_entries (is : List (Fin U.card)) :
      storedEntries (is.flatMap (Multiflow.DoubleClique.ConstantCover.extra U)) = 4*is.length := by
    induction is with
    | nil => simp [storedEntries]
    | cons i is ih =>
      simp only [List.flatMap_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
      rw [stored_append]
      rw [ih]
      simp [storedEntries,Multiflow.DoubleClique.ConstantCover.extra,Nat.add_comm]
  have lifted : storedEntries ((rows G).map (Multiflow.DoubleClique.ConstantCover.liftRow U)) =
      storedEntries (rows G) := by simp [storedEntries,Multiflow.DoubleClique.ConstantCover.liftRow,
        List.map_map,Function.comp_def]
  change storedEntries (_ ++ _) = _
  rw [stored_append]
  rw [lifted,extra_entries,List.length_finRange]

theorem matrix_linear_size (U : Finset (Fin G.nE)) :
    let D := QueryBudget.graphSize G
    Width G U ≤ 2*D ∧ (matrix U).length ≤ 7*D ∧ storedEntries (matrix U) ≤ 16*D := by
  let D := QueryBudget.graphSize G
  obtain ⟨_,dimBound,rowBound⟩ := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds G
  have u : U.card ≤ G.nE := by simpa using Finset.card_le_univ U
  have edges : G.nE ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have terms : storedEntries (rows G) ≤ 3*(rows G).length := widths G
  rw [matrix_entries,matrix_size]
  change dim G+U.card ≤ 2*D ∧ _ ≤ 7*D ∧ _ ≤ 16*D
  change dim G ≤ D at dimBound
  change (rows G).length ≤ 4*D at rowBound
  omega

end Multiflow.DoubleClique.ConstantCover
