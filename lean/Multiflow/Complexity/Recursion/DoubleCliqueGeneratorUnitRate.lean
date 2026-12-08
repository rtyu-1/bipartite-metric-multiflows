import Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork

/-! Transfer an arbitrary logarithmic exponent from the physical unit
solver to the original input. At most one call is made per positive
generator, regardless of the generator's encoded multiplicity. -/
namespace Multiflow.DoubleClique.GeneratorUnitRate
open GeneratorChannels
open private dims from Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
variable {n m : ℕ}

/-- The input dimension used by the mixed unit solver. -/
def dimension (H : Network n m) := 1+H.nV+11*H.nE

def unitRate (C e x : ℕ) := C*x^3*(x.sqrt+1)*(1+Nat.clog 2 x)^e

def coefficient (C e : ℕ) := C*53312^3*246*20^e

theorem mono (C e : ℕ) {x y : ℕ} (h : x≤y) : unitRate C e x≤unitRate C e y :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 3))
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 h) 1) e)

theorem dimension_le {G : Network n m} {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    dimension (FourGraph G g (unitRows g))≤8*(2*childDimension G) := by
  let H := FourGraph G g (unitRows g)
  have h := piece_child_dimension g adm
  change 2+H.nV+H.nE≤childDimension G at h
  change 1+H.nV+11*H.nE≤_
  omega

/-- The linear generator count and the log-squared expansion of the
unit instance contribute one power of the input size and seven logarithms. -/
theorem aggregate (G : Network n m) (C e : ℕ) :
    let N := inputSize G
    G.nE*unitRate C e (8*(2*childDimension G)) ≤
      coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e) := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  obtain ⟨sz,rt,lg⟩ := dims G
  change D≤6664*N*L^2 at sz
  change D.sqrt+1≤82*(N.sqrt+1)*L at rt
  change 1+Nat.clog 2 D≤17*L at lg
  have size : 8*D≤53312*N*L^2 := (Nat.mul_le_mul_left 8 sz).trans_eq (by ring)
  have root : (8*D).sqrt+1≤246*(N.sqrt+1)*L := by
    have small : (8*D).sqrt+1≤3*(D.sqrt+1) := by
      apply Nat.succ_le_of_lt
      apply Nat.sqrt_lt'.2
      calc 8*D ≤ 9*D := by omega
           _ < 9*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
           _ = _ := by ring
    exact small.trans ((Nat.mul_le_mul_left 3 rt).trans_eq (by ring))
  have logs : 1+Nat.clog 2 (8*D)≤20*L := by
    have a : Nat.clog 2 (8*D) ≤ 3+Nat.clog 2 D := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.le_pow_clog (by decide) D)
    have : 0<L := by dsimp [L];omega
    omega
  have edges : G.nE≤N := by dsimp [N,inputSize];omega
  have per := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size 3)) root)
    (Nat.pow_le_pow_left logs e)
  change G.nE*unitRate C e (8*D)≤coefficient C e*N^4*(N.sqrt+1)*L^(7+e)
  apply (Nat.mul_le_mul edges per).trans_eq
  unfold coefficient
  rw [mul_pow 20 L e, pow_add L 7 e]
  ring

end Multiflow.DoubleClique.GeneratorUnitRate
