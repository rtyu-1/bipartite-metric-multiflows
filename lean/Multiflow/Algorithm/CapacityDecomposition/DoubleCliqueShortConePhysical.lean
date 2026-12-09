import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConePhysical
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun

/-! Transport the computed short-representative cone to physical edge
coordinates and recover the dimension bound for general initial frames. -/

namespace Multiflow.Algorithm.ArithmeticCone.ShortCone

open Matrix ArithmeticDivision
variable {p d : ℕ} {f : Frame p} {x : Coords p}

theorem Result.physical_target (out : Result f x) (E : Matrix (Fin d) (Fin p) ℤ) (r : Fin d) :
    (∑ i, ((E*out.frame.A) r i : ℚ)*out.b i) = physical E x r :=
  congrFun ((physical_mul E out.frame.A out.b).trans (congrArg (physical E) out.preserves)) r

theorem Result.physical_columns (out : Result f x) (E : Matrix (Fin d) (Fin p) ℤ) (i : Fin p) (r : Fin d) :
    physical (E*f.A) (out.rayCoords i) r = ((E*out.frame.A) r i : ℚ) := by
  rw [physical_mul,show current f.A (out.rayCoords i)=(fun j=>(out.frame.A j i:ℚ)) from funext (out.rays i)]
  simp [physical,Matrix.mul_apply]

private theorem precision_log (p K : ℕ) :
    1+Nat.clog 2 (3*FastMultiplier.precision p K) ≤ 8+p+K := by
  have arg : 3*FastMultiplier.precision p K ≤ 2^(7+p+K) := by
    simp only [FastMultiplier.precision,pow_add]
    calc
      3*(32*(p+1)*(K+1)) = 96*(p+1)*(K+1) := by ring
      _ ≤ 2^7*2^p*2^K := Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self : p+1≤2^p))
        (Nat.lt_two_pow_self : K+1≤2^K)
  have log := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp arg
  omega

set_option maxHeartbeats 2200000 in
private theorem dimension_budget (p u : ℕ) :
    let K := p*u+1
    4*p*(p*u)*fixedCost p K + dropCost p K*(p*u) + 3*(p+1)^2 ≤
      10^7*(p+1)^6*(1+u)^4 := by
  let K := p*u+1
  let charge (l : ℕ) := 20200*(p+1)*(K+1)*l^2+2*p+
    (p+1)*(p+K+1)+3*p+2*(64*(p+1)*(K+1)+p)+22*p+(2+6*(K+K))+4+(p+K)*p*25+12*(p+1)^2
  have mono : Monotone charge := by
    intro a b le
    dsimp [charge]
    gcongr
  have step : fixedCost p K ≤ charge (8+p+K) := mono (precision_log p K)
  calc
    _ ≤ 4*p*(p*u)*charge (8+p+K)+dropCost p K*(p*u)+3*(p+1)^2 := by
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      exact Nat.mul_le_mul_left _ step
    _ ≤ _ := by
      dsimp [charge,K,dropCost]
      zify
      rw [←sub_nonneg]
      ring_nf
      positivity

theorem Result.dimension_cost (f : Frame p) (x : Coords p) (out : Result f x)
    (a : ℕ) (ha : Height f.A ((2:ℤ)^a)) :
    out.work ≤ 10^7*(p+1)^6*(1+a+Nat.clog 2 p)^4 := by
  let h := Nat.clog 2 p
  let E := p*(a+h)
  have det : f.d ≤ 2^E := (f.initial_height (Nat.le_pow_clog (by decide : 1<2) p) ha).1
  have cl : Nat.clog 2 f.d≤E := (Nat.le_pow_iff_clog_le (by decide : 1<2)).1 det
  have lg : Nat.log 2 f.d≤E := (Nat.log_le_clog ..).trans cl
  have bits : f.d<2^(E+1) := det.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have rounds := (out.rounds f x).trans (Nat.mul_le_mul_left (4*p) cl)
  have total := out.bills (E+1) bits
  have cost := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right (fixedCost p (E+1)) rounds)
    (Nat.mul_le_mul_left (dropCost p (E+1)) lg)) (3*(p+1)^2)
  simpa only [h,Nat.add_assoc] using total.trans (cost.trans (dimension_budget p (a+h)))

end Multiflow.Algorithm.ArithmeticCone.ShortCone
