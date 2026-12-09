import Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers

/-! Cost of the complete bounded primal–dual row query. A physical minimizing
label and the normalized multipliers of every sparse row share one LP run. -/
namespace Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers
open Multiflow.AlgorithmArithmeticSparse SparseNewton SparseValue
open private size_bounds from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
variable {n m : ℕ} {G : Network n m}

private theorem row_work {d : ℕ} (rs : List (Constraint d)) :
    (rs.map fun r => 4*r.terms.length+5).sum =
      4*(rs.map fun r => r.terms.length).sum + 5*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    ring

/-- Rebuilding rows, one extra Newton direction at the final point, and
two row-width dot products plus the scalar multiplier arithmetic per row. -/
theorem weightsWork_bound (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    (weightsWork G x q t).ops ≤ 182*(QueryBudget.graphSize G)^2 := by
  let D := QueryBudget.graphSize G
  obtain ⟨one,_,rs⟩ := size_bounds G
  change 1 ≤ D at one
  change (rows G).length ≤ 4*D at rs
  have ds : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D one
  have cp : (Prepared.compile G).ops ≤ 32*D^2 := Prepared.compile_ops G
  have newton : (Barrier.direction G x q).ops ≤ 81*D^2 := Barrier.direction_quadratic G x q
  rw [weightsWork_ops,row_work]
  change _ ≤ 182*D^2
  nlinarith only [ds,one,rs,cp,newton,widths G]

/-- Extra work to reconstruct the final barrier scale. I is the total
number of growth and cooling steps; only the growth power is replayed. -/
theorem scaleWork_bound (G : Network n m) (B : ℕ) :
    (scaleWork (rows G).length B).ops ≤
      14 + 12*QueryBudget.graphSize G + 4*QueryBudget.iterations G B := by
  have h := scaleWork_ops (rows G).length B
  have rs := (size_bounds G).2.2
  unfold QueryBudget.iterations
  dsimp only
  omega

/-- Explicit graph-dimension and capacity dependence of the executable
entry, including the winning labels and all normalized row multipliers.
D = (1 + number of coordinates)(1 + vertices + edges). -/
theorem solveReport_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (solveReport hn hm c).ops ≤ 1400000*(QueryBudget.graphSize G)^2*
      ((QueryBudget.graphSize G).sqrt+1) *
        QueryBudget.logFactor (QueryBudget.graphSize G) (BoundedQuery.upper c) := by
  let D := QueryBudget.graphSize G
  let U := BoundedQuery.upper c
  let B := BoundedQuery.ratio G U
  let p := objectiveVector G c
  let r := (rows G).length
  let s := scaleWork r B
  let run := Prepared.pricePoint G p B
  let L := QueryBudget.logFactor D U
  have runCost : run.ops ≤ 1300000*D^2*(D.sqrt+1)*L :=
    Prepared.pricePoint_bound G p U B (Nat.le_refl _)
  have mulCost := weightsWork_bound G run.value (Newton.scale s.value p) s.value
  change (weightsWork G run.value (Newton.scale s.value p) s.value).ops ≤ 182*D^2 at mulCost
  have scl : s.ops ≤ 14+12*D+4*QueryBudget.iterations G B := scaleWork_bound G _
  have it : QueryBudget.iterations G B ≤ 6400*(D.sqrt+1)*L :=
    QueryBudget.iterations_bound G U B (Nat.le_refl _)
  obtain ⟨one,d,_⟩ := size_bounds G
  change 1 ≤ D at one
  change dim G ≤ D at d
  have ds : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D one
  have oneL : 1 ≤ L := by dsimp [L,QueryBudget.logFactor]; omega
  have oneBlock : 1 ≤ (D.sqrt+1)*L := Nat.mul_pos (Nat.zero_lt_succ _) oneL
  have small : D^2 ≤ D^2*((D.sqrt+1)*L) := Nat.le_mul_of_pos_right _ oneBlock
  have steps : (D.sqrt+1)*L ≤ D^2*((D.sqrt+1)*L) := Nat.le_mul_of_pos_left _ (one.trans ds)
  simp only [solveReport,← row_count G]
  change run.ops + 128*D^2 + s.ops + dim G + (weightsWork G run.value (Newton.scale s.value p) s.value).ops + 6
      ≤ 1400000*D^2*(D.sqrt+1)*L
  nlinarith only [runCost,mulCost,scl,it,one,d,ds,small,steps]

/-- For capacities at most 4m+1 the result specializes to the soft
five-halves bound in the number of physical vertices and edges. -/
theorem solveReport_physical (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (cap : ∀ e, c e ≤ 4*G.nE+1) :
    let s := 1+G.nV+G.nE
    (solveReport hn hm c).ops ≤ 448000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  have upper := BoundedQuery.upper_le c _ cap
  have shape := Nat.mul_le_mul_left 1400000 (QueryBudget.physical_shape G upper)
  dsimp only at shape ⊢
  exact (solveReport_bound hn hm c).trans (by simpa only [← Nat.mul_assoc] using shape)

end Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers
