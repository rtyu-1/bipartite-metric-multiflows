import Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
import Multiflow.Optimization.Rounding.DoubleCliqueRowArcs

/-! A uniform physical range for all the signed arc coordinates of the
computed pricing dual. At the comparison embedding the physical lengths are
at most two, leaving slack at least six in every upper length constraint. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual

open Multiflow.AlgorithmArithmeticSparse
open Barrier (RowIndex row)
open Island EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private theorem upper_margin (hn : 0<n) (f : Pinned G) (a : Kind G)
    (upper : highLength G a = true) :
    6 ≤ slack (toRow G a) (SparseValue.comparison hn f) := by
  cases a with
  | arc | lower => contradiction
  | upper j =>
    obtain ⟨e|⟨i,v⟩,rfl⟩ := (index G).surjective j
    · rw [toRow,upper_slack]
      change 6 ≤ 8 - length G (SparseValue.comparison hn f) e
      rw [SparseValue.comparison,encode_length]
      have price : (edgeLength f e : ℚ) ≤ 4 := by exact_mod_cast edgeLength_le_four f e
      linarith
    · simp [highLength] at upper

/-- A pinned comparison label pays for the entire mass on all upper
physical length constraints, with six units of margin per multiplier. -/
theorem upper_mass_le (hn : 0<n) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0 ≤ w j) (station : IsStationary G c w) (f : Pinned G) :
    mass G w (highLength G) ≤ ((bill c f : ℚ)/2 - rowValue G w)/6 := by
  let S := Finset.univ.filter (fun j : RowIndex G => highLength G (kind G j))
  have margin (j) (mem : j ∈ S) : 6 ≤ slack (row G j) (SparseValue.comparison hn f) :=
    (kind_row G j) ▸ upper_margin hn f _ (Finset.mem_filter.mp mem).2
  have bound := subset_mass_of_stationary G c w nn station (SparseValue.comparison hn f)
    (SparseValue.comparison_feasible hn f) S 6 (by norm_num) margin
  have eq : SparseValue.cost c (SparseValue.comparison hn f) = (bill c f : ℚ)/2 :=
    by linarith only [SparseValue.comparison_cost hn c f]
  simpa only [S,Finset.sum_filter,mass,eq] using bound

/-- The near-optimal row dual returned by the bounded solver puts total
mass strictly below one twenty-fourth on the upper edge-length boxes. -/
theorem solve_upper_mass (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm c).mass[j]
    mass G w (highLength G) < 1/24 := by
  let out := BoundedMultipliers.solve hn hm c
  let w := fun j : RowIndex G => out.mass[j]
  obtain ⟨_,nn,station,_⟩ := BoundedMultipliers.solve_spec hn hm c
  have gap : (bill c out.label : ℚ) < 2*rowValue G w + 1/2 :=
    BoundedMultipliers.solve_half_gap hn hm c
  have bound := upper_mass_le hn c w nn station out.label
  change mass G w (highLength G) < _
  linarith only [gap,bound]

/-- The sum of absolute flows on an individual physical edge includes every
coordinate, and still exceeds the capacity by less than one twenty-fourth. -/
theorem solve_net_load (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm c).mass[j]
    (∑ i, |net G w i e|) < (c e : ℚ)+1/24 := by
  let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm c).mass[j]
  obtain ⟨_,nn,station,_⟩ := BoundedMultipliers.solve_spec hn hm c
  have box := solve_upper_mass hn hm c
  have atMost : mass G w (atUpper (index G (.inl e))) ≤ mass G w (highLength G) := by
    rw [←total_length_boxes]
    exact Finset.single_le_sum (f:=fun a => mass G w (atUpper (index G (.inl a))))
      (fun a _ => mass_nonneg G w nn _) (Finset.mem_univ e)
  change mass G w (highLength G) < _ at box
  change (∑ i, |net G w i e|) < _
  linarith only [net_load G w nn e,arcLoad_le G c w nn station e,atMost,box]

/-- Integer-endpoint range for sampling an individual edge flow. -/
theorem solve_net_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm c).mass[j]
    |net G w i e| ≤ (c e : ℚ)+1 := by
  let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm c).mass[j]
  have single : |net G w i e| ≤ ∑ a, |net G w a e| :=
    Finset.single_le_sum (f:=fun a => |net G w a e|) (fun a _ => abs_nonneg (net G w a e)) (Finset.mem_univ i)
  have bound := solve_net_load hn hm c e
  change (∑ a, |net G w a e|) < _ at bound
  change |net G w i e| ≤ _
  linarith only [single,bound]

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual
