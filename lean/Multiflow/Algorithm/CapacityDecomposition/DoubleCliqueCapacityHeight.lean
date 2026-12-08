import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates

/-! The starting lattice coordinates have bit length bounded entirely by
the graph dimensions. Each parity pivot modifies a single coordinate by
subtracting at most m other coordinates before dividing by two. -/
namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone Matrix Finset GeneratorAssembly
open private Square ZV coeff other divide ChartFor ChartFor.encode buildChart from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates
open private basisMatrix from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
variable {d n m : ℕ} {G : Network n m}

private theorem divide_height (a y : ZV d) (p i : Fin d) {H : ℤ}
    (nn : 0 ≤ H) (hy : ∀ j, |y j| ≤ H) : |divide a p y i| ≤ (d+1) * H := by
  have cabs (j) : |coeff a p j * y j| ≤ H := by
    by_cases eq : j = p
    · simp [coeff,eq,hy]
    · have h : a j % 2 = 0 ∨ a j % 2 = 1 := by omega
      rcases h with z|o
      · simp [coeff,eq,z,nn]
      · simp [coeff,eq,o,hy]
  have ho : |other a p y| ≤ (d:ℤ)*H := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ univ.erase p, H := sum_le_sum (fun j _ => cabs j)
      _ ≤ (d:ℤ)*H := by
        simp only [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ nn
        exact_mod_cast (show (univ.erase p).card ≤ d by simp)
  have top : H ≤ (d+1:ℤ) * H := by nlinarith [mul_nonneg (Int.natCast_nonneg d) nn]
  by_cases eq : i = p
  · subst i
    simp only [divide,Function.update_self]
    have hx := (abs_le.mp (hy p))
    have h := abs_le.mp ho
    rw [abs_le,add_mul,one_mul]
    constructor <;> omega
  · simpa [divide,eq] using (hy i).trans top

private theorem chart_height (rows : List (ZV d)) (x : ZV d) {H : ℤ}
    (nn : 0 ≤ H) (hx : ∀ j, |x j| ≤ H) (i) :
    |ChartFor.encode (buildChart rows) x i| ≤ 2^(d*rows.length) * H := by
  induction rows generalizing i with
  | nil => simpa [buildChart] using hx i
  | cons r rs ih =>
    let M : ℤ := 2^(d*rs.length)*H
    have nM : 0 ≤ M := mul_nonneg (by positivity) nn
    have scale : (d+1:ℤ) ≤ (2:ℤ)^d := by exact_mod_cast Nat.lt_two_pow_self (n:=d)
    have B : (2:ℤ)^(d*(r::rs).length) * H = 2^d * M := by
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,M]
      ring
    rw [B]
    unfold buildChart
    dsimp only
    split
    · exact (ih (i:=i)).trans (le_mul_of_one_le_left nM (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)))
    · rename_i p hit
      exact (divide_height _ _ p i nM (fun j => ih (i:=j))).trans (mul_le_mul_of_nonneg_right scale nM)

/-- Uniform integer coefficient bound in the initialized graph chart. -/
theorem parityChart_encode_bound (G : Network n m) (x : Fin G.nE → ℤ) {H : ℤ}
    (nn : 0 ≤ H) (hx : ∀ j, |x j| ≤ H) (i) :
    |(parityChart G).encode x i| ≤ (2:ℤ)^(G.nE * G.nV) * H := by
  let vs := (List.finRange G.nV).filter fun v => decide (∀ t, v ≠ G.terminal t)
  have len : (vs.map (incidence G)).length ≤ G.nV := by
    simpa only [List.length_map,List.length_finRange,vs] using
      (List.length_filter_le (fun v => decide (∀ t, v ≠ G.terminal t)) (List.finRange G.nV))
  exact (chart_height (vs.map (incidence G)) x nn hx i).trans <|
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ len)) nn

private theorem ray_coordinate_small (r : Ray G) (e : Fin G.nE) : |((r.column e:ℕ):ℤ)| ≤ 2 := by
  cases r with
  | slack j => by_cases eq : j=e <;> simp [Ray.column,eq]
  | path R => by_cases used : R.uses e = true <;> simp [Ray.column,used]

variable (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ)
  (ps : Counts G) (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps))
  (adm : Admissible G l) (opt : value (interpret den ps) = dualCost G c l)

theorem buildStart_height :
    Height (buildStart (parityChart G) c euler den ps l valid adm opt).f.A
      ((2:ℤ)^(G.nE*G.nV+1)) := by
  let B := complete (compress c den ps l valid adm opt)
  change Height (basisMatrix (parityChart G) B) _
  intro i j
  simpa [basisMatrix,pow_succ] using
    parityChart_encode_bound G (fun e => ((B.ray j).column e : ℤ)) (by norm_num : (0:ℤ)≤2)
      (ray_coordinate_small (B.ray j)) i

/-- Computed descent work on sensitive raw capacities, with no height or
determinant premise on the initial basis. The upper bound uses graph sizes only. -/
theorem input_descent_work :
    (buildStart (parityChart G) c euler den ps l valid adm opt).run.work ≤
      10^7 * (G.nE+1)^6 * (1+(G.nE*G.nV+1)+Nat.clog 2 G.nE)^4 :=
  Start.cost_bound _ _ (buildStart_height c euler den ps l valid adm opt)

end Multiflow.DoubleClique.CapacityRays
