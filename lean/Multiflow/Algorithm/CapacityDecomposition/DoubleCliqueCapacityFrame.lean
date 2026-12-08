import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRayStock
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConePhysical

/-! Refine a containing frame in the ordinary-vertex parity lattice.
A completion column is allowed to be arbitrary slack with zero initial
weight. Positive final multiplicity automatically excludes every initial
zero-weight column from that generator's certificate. -/

namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone Matrix Finset
variable {n m p : ℕ} {G : Network n m}

def incidence (G : Network n m) (v : Fin G.nV) (e : Fin G.nE) : ℤ :=
  (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0)

/-- Linear parity-chart data at the start of descent. `E` maps lattice
coordinates to physical edges, and `f` is the square containing frame. -/
structure Start (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) (p : ℕ) where
  E : Matrix (Fin G.nE) (Fin p) ℤ
  f : Frame p
  b : Coords p
  nn : ∀ j, 0 ≤ b j
  ray : Fin p → Ray G
  tight : ∀ j, 0 < b j → (ray j).Tight l
  columns : ∀ e j, (E * f.A) e j = ((ray j).column e : ℤ)
  target : ∀ e, physical E (current f.A b) e = c e
  lattice : ∃ x : Fin p → ℤ, ∀ j, current f.A b j = (x j : ℚ)
  even : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ j, (2:ℤ) ∣ ∑ e, incidence G v e * E e j
  width : p ≤ G.nE

variable {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Start G c l p)

/-- Refine the initialized physical frame using the maintained pool of short representatives. -/
def Start.run := ShortCone.run S.f S.b S.nn

def Start.capacity (i : Fin p) (e : Fin G.nE) : ℕ :=
  ((S.E * S.run.frame.A) e i).toNat

def Start.rows (i : Fin p) : Pool G :=
  List.ofFn fun j => (S.ray j, S.run.rayCoords i j)

private theorem Start.capacity_cast (i : Fin p) (e : Fin G.nE) :
    (S.capacity i e : ℤ) = (S.E * S.run.frame.A) e i := by
  have cols := S.run.physical_columns S.E i e
  have nn : 0 ≤ physical (S.E * S.f.A) (S.run.rayCoords i) e := by
    unfold physical
    exact sum_nonneg fun j _ => mul_nonneg (by rw [S.columns]; positivity) (S.run.rays_nn i j)
  have h : (0 : ℤ) ≤ (S.E * S.run.frame.A) e i := by exact_mod_cast nn.trans_eq cols
  exact Int.toNat_of_nonneg h

theorem Start.recombine (e : Fin G.nE) :
    (∑ i, S.run.b i * (S.capacity i e : ℚ)) = c e := by
  have cap (i : Fin p) : (S.capacity i e : ℚ) = ((S.E * S.run.frame.A) e i : ℤ) := by
    exact_mod_cast S.capacity_cast i e
  have target := S.run.physical_target S.E e
  simpa only [←cap,←S.target e,mul_comm] using target

theorem Start.multiplicity_integral (i : Fin p) : ∃ k : ℕ, S.run.b i = k := by
  obtain ⟨x,lat⟩ := S.lattice
  exact S.run.integral x lat i

theorem Start.represented (i : Fin p) (e : Fin G.nE) :
    represented (S.rows i) e = S.capacity i e := by
  have eq := S.run.physical_columns S.E i e
  have cap : (S.capacity i e : ℚ) = ((S.E * S.run.frame.A) e i : ℤ) := by exact_mod_cast S.capacity_cast i e
  rw [cap, ←eq]
  simp [CapacityRays.represented,Start.rows,List.map_ofFn,Fin.sum_ofFn,physical,S.columns,mul_comm,Function.comp_def]

private theorem Start.inverse (a : Coords p) (i : Fin p) :
    physical S.f.Z (current S.f.A a) i = (S.f.d : ℚ) * a i := by
  rw [←physical_mul, S.f.left]
  simp [physical,Matrix.smul_apply,Matrix.one_apply,mul_ite,ite_mul,zsmul_eq_mul]

private theorem Start.coordinate_sum (j : Fin p) :
    (∑ i, S.run.b i * S.run.rayCoords i j) = S.b j := by
  let t : Coords p := fun k => ∑ i, S.run.b i * S.run.rayCoords i k
  have image : current S.f.A t = current S.f.A S.b := by
    funext k
    rw [←S.run.preserves]
    unfold current
    change (∑ j, (S.f.A k j : ℚ) * ∑ i, S.run.b i * S.run.rayCoords i j) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    have rayEq := S.run.rays i k
    calc
      _ = S.run.b i * current S.f.A (S.run.rayCoords i) k := by
        rw [current,Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [rayEq,mul_comm]
  have eq := congrArg (fun y => physical S.f.Z y j) image
  change physical S.f.Z (current S.f.A t) j = physical S.f.Z (current S.f.A S.b) j at eq
  rw [S.inverse,S.inverse] at eq
  exact mul_left_cancel₀ (by exact_mod_cast S.f.positive.ne' : (S.f.d:ℚ) ≠ 0) eq

/-- A positive output column cannot draw on a dummy completion ray.
The initial coefficients are recovered by summing the final columns'
certificates in the invertible initial frame. -/
theorem Start.no_dummy (i j : Fin p) (positive : 0 < S.run.b i)
    (uses : 0 < S.run.rayCoords i j) : 0 < S.b j := by
  rw [←S.coordinate_sum j]
  exact (mul_pos positive uses).trans_le (single_le_sum
    (fun k _ => mul_nonneg (S.run.nonnegative k) (S.run.rays_nn k j)) (mem_univ i))

theorem Start.euler (i : Fin p) : InnerEuler G (S.capacity i) := by
  intro v ord
  have physicalDegree : (degree G (S.capacity i) v : ℤ) =
      ∑ e, incidence G v e * (S.E * S.run.frame.A) e i := by
    unfold degree
    push_cast
    apply sum_congr rfl
    intro e _
    rw [←S.capacity_cast]
    by_cases a : (G.edge e).1 = v <;> by_cases b : (G.edge e).2 = v <;>
      simp [incidence,a,b,add_mul,two_mul]
  have invariant : (2:ℤ) ∣ ∑ e, incidence G v e * (S.E * S.run.frame.A) e i := by
    have eq : (∑ e, incidence G v e * (S.E * S.run.frame.A) e i) =
        ∑ j, (∑ e, incidence G v e * S.E e j) * S.run.frame.A j i := by
      simp only [Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    rw [eq]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (S.even v ord j) _
  rw [←physicalDegree] at invariant
  exact even_iff_two_dvd.mpr (by exact_mod_cast invariant)

theorem Start.generator_optimal (adm : Admissible G l) (i : Fin p) (positive : 0 < S.run.b i) :
    Optimal G (S.capacity i) (stock (S.rows i)) ∧
      value (stock (S.rows i)) = dualCost G (S.capacity i) l := by
  refine stock_optimal _ _ _ ?_ (S.represented i) adm ?_
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact S.run.rays_nn i j
  · intro z hz h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact S.tight j (S.no_dummy i j positive h)

theorem Start.cost_bound (a : ℕ) (ha : Height S.f.A ((2:ℤ)^a)) :
    S.run.work ≤ 10^7 * (p+1)^6 * (1+a+Nat.clog 2 p)^4 :=
  S.run.dimension_cost _ _ a ha

end Multiflow.DoubleClique.CapacityRays
