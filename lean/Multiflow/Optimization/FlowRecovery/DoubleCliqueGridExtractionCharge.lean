import Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork

/-! Operations after the multiplier vector is available. Use the charges of
the actual materialized arc table, grid, coordinate decompositions and final
physical path assembly. The grid comparison count is already in its charge. -/
namespace Multiflow.DoubleClique.OptimizedPricing.GridExtractionCharge
open SparseNewton RowDual SparseNewton.Barrier
open private GridPricing.support_table GridPricing.grid_width from Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
open private GridPricing.numerator from Multiflow.Optimization.Rounding.DoubleCliqueGridPricing

variable {n m : ℕ} {G : Network n m}

/-- Work for building the directed auxiliary graph, finding and peeling paths,
and projecting them back, summed over the stored coordinate reports. -/
def axes (G : Network n m)
    (paths : Vector ((GeneratorAssembly.Counts G × ℕ × ℕ) × ℕ) (k n m)) : ℕ :=
  (∑ i : Fin (k n m), paths[i].1.2.1) + (∑ i : Fin (k n m), paths[i].1.2.2)
    + ∑ i : Fin (k n m), paths[i].2

def allowance (G : Network n m) (w : ℕ) : ℕ :=
  100*QueryBudget.graphSize G +
    (21+n+m+G.nE+4*w+k n m*G.nE*(3*w+4)) +
    (k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) +
      GridPeelWork.peelAllowance G + k n m*(64*(1+G.nV+G.nE)^2)) +
    (G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV)))

/-- The bound does not require different LP solvers to choose the same
multipliers. It applies to the actual integer paths of any supplied vector. -/
theorem bound (b : Fin G.nE → ℕ) (weights : RowIndex G → ℚ) (joinOps : ℕ)
    (hJoin : joinOps ≤ G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV))) :
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    let arc := netTable G weights
    let quant := GridPricing.quantizedTable G K U arc.value
    let paths := GridPricing.completeAxes G (GridPricing.numerator quant.values)
    arc.ops + quant.ops + axes G paths + joinOps ≤ allowance G ((K*(U+1)).log2+1) := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let arc := netTable G weights
  let quant := GridPricing.quantizedTable G K U arc.value
  let J := GridPricing.numerator quant.values
  let paths := GridPricing.completeAxes G J
  have supports : (∑ i : Fin (k n m), paths[i].1.2.1) ≤
      k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) := by
    convert GridPricing.support_table J using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [paths,GridPricing.completeAxes,GridPricing.axisTable,Fin.getElem_fin,Vector.getElem_ofFn]
    rfl
  have peels : (∑ i : Fin (k n m), paths[i].1.2.2) ≤ GridPeelWork.peelAllowance G := by
    simp only [paths,GridPricing.completeAxes,Fin.getElem_fin,Vector.getElem_ofFn]
    exact GridPeelWork.coordinates_bound J
  have aux : (∑ i : Fin (k n m), paths[i].2) ≤ k n m*(64*(1+G.nV+G.nE)^2) := by
    simpa only [paths,GridPricing.complete_get,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => GridPeelWork.fullAxis_aux_bound G (J (number.symm i)))
  have grid := GridQuantWork.ops_bound G K U (fun i e => arc.value[number i][e])
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (netTable_bound G weights) grid)
    (Nat.add_le_add (Nat.add_le_add supports peels) aux)) hJoin

/-- Each query of an original graph uses only this graph-dependent grid width. -/
theorem bounded_width (b : Fin G.nE → ℕ)
    (h : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    allowance G ((GridArcs.denominator G*(BoundedQuery.upper b+1)).log2+1)
      ≤ allowance G (34*(1+Nat.clog 2 (1+G.nV+G.nE))) := by
  have width := GridPricing.grid_width G b h
  have le : (GridArcs.denominator G*(BoundedQuery.upper b+1)).log2+1 ≤
      34*(1+Nat.clog 2 (1+G.nV+G.nE)) := by
    dsimp only at width
    omega
  unfold allowance
  gcongr

end Multiflow.DoubleClique.OptimizedPricing.GridExtractionCharge
