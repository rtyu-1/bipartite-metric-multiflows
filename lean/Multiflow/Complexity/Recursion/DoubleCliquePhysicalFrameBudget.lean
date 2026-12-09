import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityHeight
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart

/-! Graph-size bound for the actual determinant, Gram solves and signed
residue initialization of a physical parity frame. -/
namespace Multiflow.DoubleClique.CapacityRays
open Algorithm.ArithmeticCone
open private basisMatrix basis_nonsingular from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem rayHeight (r : Ray G) (e : Fin G.nE) : |(r.column e:ℤ)| ≤ 2 := by
  cases r with
  | path p => by_cases used : p.uses e <;> simp [Ray.column,used]
  | slack j => by_cases eq : j=e <;> simp [Ray.column,eq]

/-- The only heights entering the signed divisions come from path-incidence
and doubled-slack columns encoded in the graph's own parity chart. -/
theorem basisFrame_work (B : FullBasis G c l) :
    let s := 1+G.nV+G.nE
    (basisFrame (parityChart G) B).ops ≤ 72*s^4*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let H := 2*(G.nE+1)^G.nV
  have pos : 0<s := by dsimp [s];omega
  have e : G.nE+1≤s := by dsimp [s];omega
  have v : G.nV≤s := by dsimp [s];omega
  have height (i j : Fin G.nE) : |basisMatrix (parityChart G) B i j| ≤ (H:ℤ) := by
    simpa [basisMatrix,H] using parityChart_encode_height G _ 2 (rayHeight (B.ray j)) i
  have raw := Frame.fastWork_height _ (basis_nonsingular (parityChart G) B) H height
  have bits : Nat.clog 2 H ≤ 1+G.nV*Nat.clog 2 s := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    calc
      H ≤ 2*(2^(Nat.clog 2 s))^G.nV := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (e.trans (Nat.le_pow_clog (by decide) s)) _)
      _ = _ := by rw [←pow_mul,add_comm,pow_succ,Nat.mul_comm 2,Nat.mul_comm (Nat.clog 2 s)]
  let k := frameCofactorBits G.nE H
  have l1 : Nat.clog 2 (G.nE-1) ≤ Nat.clog 2 s := Nat.clog_mono_right 2 (by omega)
  have kbound : k ≤ 3*s^2*L := by
    unfold k frameCofactorBits
    calc
      _ ≤ (Nat.clog 2 s+(1+s*Nat.clog 2 s))*s+1 := by
        gcongr <;> first | exact l1 | exact bits.trans (by gcongr) | omega
      _ ≤ _ := by
        dsimp [L]
        nlinarith only [Nat.one_le_iff_ne_zero.mpr pos.ne',Nat.zero_le (Nat.clog 2 s),
          Nat.mul_le_mul_right (Nat.clog 2 s) (Nat.le_mul_of_pos_right s pos),
          Nat.le_mul_of_pos_right s pos]
  have ep : G.nE≤s := by omega
  have small := raw.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 4))
    (Nat.mul_le_mul (Nat.mul_le_mul ep ep) (Nat.add_le_add_left (Nat.mul_le_mul_left 6 kbound) 14)))
  change (basisFrame (parityChart G) B).ops ≤ 72*s^4*L
  apply small.trans
  have lp : 0<L := by dsimp [L]; omega
  have s2 : s*s≤s^4 := by simpa only [sq] using Nat.pow_le_pow_right pos (by decide : 2≤4)
  let T := s^4*L
  have top : s^4 ≤ T := Nat.le_mul_of_pos_right _ lp
  calc
    _ = 32*s^4 + 14*(s*s) + 18*T := by dsimp [T]; ring
    _ ≤ 32*T + 14*T + 18*T := Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 32 top) (Nat.mul_le_mul_left 14 (s2.trans top))) _
    _ ≤ 72*T := by omega
    _ = 72*s^4*L := by dsimp [T]; ring

end Multiflow.DoubleClique.CapacityRays
