import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorHeight
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueFrameSolver

/-! The common denominator used when reserving integral units on a generator
divides the initial lattice index. This applies to the computed lcm of its
path weights, including when completion added unused slack axes. -/
namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone Matrix Finset GeneratorAssembly GeneratorCore
open private Start.inverse from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityFrame
variable {p n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

theorem Start.rayDen_dvd (S : Start G c l p) (i j : Fin p) :
    (S.run.rayCoords i j).den ∣ S.f.d := by
  let z : ℤ := (S.f.Z * S.run.frame.A) j i
  have mul : S.f.d * S.run.rayCoords i j = (z : ℚ) := by
    rw [← Start.inverse S]
    simp only [physical, S.run.rays, z, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have eq : S.run.rayCoords i j = Rat.divInt z S.f.d := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast S.f.positive.ne' : (S.f.d : ℚ) ≠ 0)).2
      ((mul_comm _ _).trans mul)
  rw [eq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z S.f.d)

private theorem lcm_path_dvd (rs : Pool G) (d : ℕ)
    (member : ∀ z ∈ rs, z.2.den ∣ d) : commonDen (rationalStock rs) ∣ d := by
  induction rs with
  | nil => exact one_dvd _
  | cons head rs ih =>
    have tail := ih (fun z hz => member z (List.mem_cons_of_mem _ hz))
    have first := member head List.mem_cons_self
    rcases head with ⟨r,q⟩
    cases r with
    | path a => exact Nat.lcm_dvd first tail
    | slack _ => exact tail

theorem Start.generator_den_dvd (S : Start G c l p) (i : Fin p) (pos : 0 < S.run.b i) :
    (FrameSolver.piece S i pos).den ∣ S.f.d := by
  apply lcm_path_dvd
  intro z hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact S.rayDen_dvd i j

/-- Independent of the input capacities and the input stock denominator. -/
theorem generator_den_bound (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ)
    (ps : Counts G) (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps))
    (adm : Admissible G l) (opt : value (interpret den ps) = dualCost G c l) (i : Fin G.nE)
    (pos : 0 < (buildStart (parityChart G) c euler den ps l valid adm opt).run.b i) :
    (FrameSolver.piece (buildStart (parityChart G) c euler den ps l valid adm opt) i pos).den ≤
      2^(G.nE*(G.nE*G.nV+1+Nat.clog 2 G.nE)) := by
  let S := buildStart (parityChart G) c euler den ps l valid adm opt
  have initial := (S.f.initial_height (Nat.le_pow_clog (by decide : 1<2) G.nE)
    (buildStart_height c euler den ps l valid adm opt)).1
  exact (Nat.le_of_dvd S.f.positive (S.generator_den_dvd i pos)).trans initial

end Multiflow.DoubleClique.CapacityRays
