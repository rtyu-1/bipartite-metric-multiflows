import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointCost
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

/-! On a walk outside the four fork arms, the midpoint bill pays the sum
of the distances of the three pinned maps. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- The sum of the three endpoint distances, in doubled site units,
is bounded by the midpoint bill on any exterior subwalk. -/
theorem midpointBill_walk_lower (D : FourFork G c v) (f : Fin 3 → Pinned G)
    (xs : PhysicalSteps G) {u w} (walk : G.WalksTo u xs w)
    (away : ∀ z ∈ xs, z.1 ∉ D.armSet) :
    (∑ i, (siteDist ((f i).val u) ((f i).val w) : ℝ)) ≤
      2 * (xs.map fun z => midpointBill D f z.1).sum := by
  have low (i : Fin 3) : (siteDist ((f i).val u) ((f i).val w) : ℝ) ≤
      2 * (xs.map fun z => lengthOf (f i).val z.1).sum := by
    rw [← twice_prices]
    exact_mod_cast distance_le_siteCost (f i).val xs walk
  apply (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => low i).trans_eq
  clear low walk
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have hz := away z (by simp)
    have rest := ih (fun y hy => away y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,rest]
    rw [midpointBill,if_neg hz,Finset.mul_sum]

end Multiflow.DoubleClique.Island.ExteriorPrice
