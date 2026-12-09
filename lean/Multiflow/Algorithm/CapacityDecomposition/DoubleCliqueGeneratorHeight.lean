import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityHeight

/-! The computed generator capacities themselves have polynomial bit length
independent of the input capacities. Bound the certificate weights backwards
through the unimodular pivots, then return to physical edge coordinates. -/
namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone Matrix Finset GeneratorAssembly
variable {p n m : ℕ} {G : Network n m}

theorem Start.generator_capacity_le {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    (S : Start G c l p) (i : Fin p) (e : Fin G.nE) :
    S.capacity i e ≤ p * 2^(S.run.pivots+1) := by
  have repr := S.represented i e
  change CapacityRays.represented (List.ofFn fun j => (S.ray j,S.run.rayCoords i j)) e = (S.capacity i e:ℚ) at repr
  simp only [CapacityRays.represented,List.map_ofFn,Function.comp_def,Fin.sum_ofFn] at repr
  have h (j) : S.run.rayCoords i j * ((S.ray j).column e : ℚ) ≤ 2^S.run.pivots * 2 := by
    have small (r : Ray G) : r.column e ≤ 2 := by
      cases r with
      | path p => by_cases use : p.uses e = true <;> simp [Ray.column,use]
      | slack k => by_cases eq : k=e <;> simp [Ray.column,eq]
    exact mul_le_mul (S.run.ray_upper i j) (by exact_mod_cast small _) (by positivity) (by positivity)
  have cap : (S.capacity i e:ℚ) ≤ (p:ℚ)*2^(S.run.pivots+1) := by
    simpa [repr,pow_succ] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  exact_mod_cast cap

/-- All bounds in the exponent depend only on numbers of edges and vertices. -/
theorem generator_capacity_bound (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ)
    (ps : Counts G) (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps))
    (adm : Admissible G l) (opt : value (interpret den ps) = dualCost G c l) (i e : Fin G.nE) :
    (buildStart (parityChart G) c euler den ps l valid adm opt).capacity i e ≤
      G.nE * 2^(4*G.nE*(G.nE*(G.nE*G.nV+1+Nat.clog 2 G.nE))+1) := by
  let S := buildStart (parityChart G) c euler den ps l valid adm opt
  have bits := buildStart_height c euler den ps l valid adm opt
  have h := Nat.le_pow_clog (by decide : 1<2) G.nE
  have cap := (S.f.initial_height h bits).1
  have log := (Nat.le_pow_iff_clog_le (by decide : 1<2)).1 cap
  have rounds := (S.run.rounds _ _).trans (Nat.mul_le_mul_left _ log)
  exact (S.generator_capacity_le i e).trans <|
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right rounds 1))

end Multiflow.DoubleClique.CapacityRays
