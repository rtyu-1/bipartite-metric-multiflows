import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeSize

/-! Transport the unimodular cone and its computed column certificates
from lattice coordinates through the integral map to physical data rows.
The target weights remain field elements and are never expanded. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix
variable {p d : Nat}

def physical (M : Matrix (Fin d) (Fin p) ℤ) (x : Coords p) (r : Fin d) : ℚ :=
  ∑ j,(M r j:ℚ)*x j

theorem physical_mul (E : Matrix (Fin d) (Fin p) ℤ) (V : Mat p) (c : Coords p) :
    physical (E*V) c = physical E (current V c) := by
  funext i
  simp only [physical,current,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- One record per final ray. An integer-valued target multiplicity is
kept as a rational field element; the coefficients give its decomposition
in the original feasible rays. -/
structure PhysicalRay (d p : Nat) where
  data : Vector ℤ d
  multiplicity : ℚ
  initialWeights : Coords p

def Output.physicalRays {f : Frame p} {x : Coords p} (out : Output f x)
    (E : Matrix (Fin d) (Fin p) ℤ) : Vector (PhysicalRay d p) p :=
  Vector.ofFn fun i=>⟨Vector.ofFn (fun r=>(E*out.frame.A) r i),out.b i,out.rayCoords i⟩

theorem Output.physical_target {f : Frame p} {x : Coords p} (out : Output f x)
    (E : Matrix (Fin d) (Fin p) ℤ) (r : Fin d) :
    let rays := out.physicalRays E
    (∑ i : Fin p,((rays[i.val]).data[r.val]:ℚ)*(rays[i.val]).multiplicity) = physical E x r := by
  simpa only [physicalRays,Vector.getElem_ofFn] using
    (congrFun ((physical_mul E out.frame.A out.b).trans (congrArg (physical E) out.preserves)) r)

theorem Output.physical_columns {f : Frame p} {x : Coords p} (out : Output f x)
    (E : Matrix (Fin d) (Fin p) ℤ) (i : Fin p) (r : Fin d) :
    let ray := (out.physicalRays E)[i.val]
    (∀j,0≤ray.initialWeights j) ∧
      physical (E*f.A) ray.initialWeights r=(ray.data[r.val]:ℚ) := by
  simp only [physicalRays,Vector.getElem_ofFn]
  refine ⟨out.rays_nn i,?_⟩
  rw [physical_mul,show current f.A (out.rayCoords i)=(fun j=>(out.frame.A j i:ℚ)) from funext (out.rays i)]
  simp [physical,Matrix.mul_apply]

theorem Output.physical_multiplicity {f : Frame p} {x : Coords p} (out : Output f x)
    (E : Matrix (Fin d) (Fin p) ℤ) (v : Fin p → ℤ) (lattice : ∀k,x k=(v k:ℚ)) (i : Fin p) :
    ∃ n : Nat, (out.physicalRays E)[i.val].multiplicity=(n:ℚ) := by
  simpa [physicalRays] using out.integral v lattice i

end Multiflow.Algorithm.ArithmeticCone
