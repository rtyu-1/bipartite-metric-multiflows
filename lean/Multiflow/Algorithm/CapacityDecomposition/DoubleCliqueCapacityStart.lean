import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityBasis
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityParityChart
import Multiflow.Algorithm.Certificates.DoubleCliqueReserveCore
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFrame
import Batteries.Tactic.OpenPrivate

/-! Build the starting nonsingular lattice frame from the rational physical
stock. Gaussian thinning and extension act on the physical edge coordinates.
The chart encoder acts computationally only on columns with entries 0,1,2.
Its use on raw capacities is confined to a proof of lattice membership. -/
namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone Matrix Finset GeneratorAssembly
open private route_even from Multiflow.Algorithm.Certificates.DoubleCliqueReserveCore
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem incidence_cast (d : Fin G.nE → ℕ) (v : Fin G.nV) :
    (∑ e, incidence G v e * (d e:ℤ)) = (degree G d v:ℤ) := by
  unfold degree
  push_cast
  apply sum_congr rfl
  intro e _
  by_cases a : (G.edge e).1=v <;> by_cases b : (G.edge e).2=v <;> simp [incidence,a,b,add_mul,two_mul]

theorem ray_parity (r : Ray G) (v : Fin G.nV) (ord : ∀ t, v ≠ G.terminal t) :
    (2:ℤ) ∣ ∑ e, incidence G v e * (r.column e : ℤ) := by
  cases r with
  | path p =>
    rw [incidence_cast]
    have hx := even_iff_two_dvd.mp (route_even p v ord)
    exact_mod_cast hx
  | slack j =>
    simp [Ray.column,mul_ite]

private def basisMatrix (Q : ParityChart G) (B : FullBasis G c l) : Mat G.nE :=
  let columns := Vector.ofFn fun j => Vector.ofFn (Q.encode (fun e => ((B.ray j).column e : ℤ)))
  fun i j => columns[j][i]

private theorem physical_basis (Q : ParityChart G) (B : FullBasis G c l) (e j : Fin G.nE) :
    (Q.E * basisMatrix Q B) e j = ((B.ray j).column e : ℤ) :=
  by simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,basisMatrix] using congrFun (Q.restore _ (ray_parity (B.ray j))) e

private theorem basis_nonsingular (Q : ParityChart G) (B : FullBasis G c l) :
    (basisMatrix Q B).det ≠ 0 := by
  let A := (basisMatrix Q B).map (Int.castRingHom ℚ)
  let E := Q.E.map (Int.castRingHom ℚ)
  have acts j : E *ᵥ A.col j = vec (B.ray j) := by
    funext e
    have h := congrArg (fun z : ℤ => (z:ℚ)) (physical_basis Q B e j)
    simpa [Matrix.mulVec,dotProduct,Matrix.mul_apply,Q.E.map_apply,vec,A,E,Matrix.col] using h
  have lin : LinearIndependent ℚ A.col := by
    apply LinearIndependent.of_comp (Matrix.toLin' E)
    change LinearIndependent ℚ (fun j => E *ᵥ A.col j)
    simpa only [acts] using B.independent
  have ker := LinearMap.ker_eq_bot.mpr (show Function.Injective (Matrix.toLin' A) from Matrix.mulVec_injective_iff.mpr lin)
  intro zero
  have bad := LinearMap.bot_lt_ker_of_det_eq_zero (f := Matrix.toLin' A) (by
    rw [LinearMap.det_toLin']
    change ((Int.castRingHom ℚ).mapMatrix (basisMatrix Q B)).det = 0
    rw [←RingHom.map_det,zero,map_zero])
  exact bad.ne' ker

/-- The measured frame initialization used by the physical starting basis. -/
def basisFrame (Q : ParityChart G) (B : FullBasis G c l) :=
  Frame.fastWork (basisMatrix Q B) (basis_nonsingular Q B)

private theorem chart_injective (Q : ParityChart G) : Function.Injective (physical Q.E) := by
  let E := Q.E.map (Int.castRingHom ℚ)
  have nonzero : E.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix Q.E).det ≠ 0
    rw [←RingHom.map_det]
    change (Q.E.det : ℚ) ≠ 0
    exact_mod_cast Q.nonsingular
  have inj := Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero nonzero)
  exact inj

/-- Package an initialized parity frame and its completed physical basis. -/
def startFromBasis (Q : ParityChart G) (B : FullBasis G c l) (f : Frame G.nE)
    (basis : f.A=basisMatrix Q B) (euler : InnerEuler G c) : Start G c l G.nE := by
  have col (e j : Fin G.nE) : (Q.E*f.A) e j=((B.ray j).column e:ℤ) := by
    rw [basis]; exact physical_basis Q B e j
  have target : ∀ e, physical Q.E (current f.A B.weight) e=c e := by
    intro e
    rw [←physical_mul]
    simpa [physical,col,vec,mul_comm] using B.capacity e
  refine ⟨Q.E,f,B.weight,B.nn,B.ray,B.tight,col,target,?_,Q.even,le_refl _⟩
  let x : Fin G.nE → ℤ := fun e => c e
  have restore := Q.restore x (fun v ord => by
    rw [show (∑ e, incidence G v e * x e) = (degree G c v : ℤ) from incidence_cast c v]
    exact_mod_cast even_iff_two_dvd.mp (euler v ord))
  refine ⟨Q.encode x, ?_⟩
  have eq : current f.A B.weight = fun i => ((Q.encode x i : ℤ) : ℚ) := by
    apply chart_injective Q
    funext e
    rw [target]
    have h := congrArg (fun v : ℤ => (v:ℚ)) (congrFun restore e)
    simpa [physical,Matrix.mulVec,dotProduct,x] using h.symm
  exact congrFun eq

/-- No input basis, coordinates, cofactors or multiplicities are provided
by the caller. All numerical fields of the initial frame are computed. -/
def buildStart (Q : ParityChart G) (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (den : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) : Start G c l G.nE :=
  let B := complete (compress c den ps l valid adm opt)
  startFromBasis Q B (basisFrame Q B).value rfl euler

end Multiflow.DoubleClique.CapacityRays
