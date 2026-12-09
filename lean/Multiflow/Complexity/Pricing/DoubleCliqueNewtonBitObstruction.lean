import Multiflow.Complexity.Pricing.DoubleCliqueEdgeBarrierWitness
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! The bounded pricing query with zero target and the same iteration count
and starting point used by the release's exact pricing solver. -/

namespace Multiflow.DoubleClique.ExactNewtonDenominator

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing.SparseNewton
open OptimizedPricing.SparseNewton.Barrier

/-- Actual number of hot steps in an all-zero query (objective budget 256). -/
def zeroSteps (r : ℕ) := Newton.Schedule.steps r (4*((r:ℚ)+1)/(1/(256:ℚ)))

set_option maxHeartbeats 550000 in
/-- Without rounding the prepared pricing program's final point has a tiny
zero-objective Newton decrement, even for a query whose answer is trivial. -/
theorem prepared_zero_energy {p q : ℕ} (G : Network p q) :
    let z := Vector.replicate (dim G) (0 : ℚ)
    let x := (Prepared.pricePoint G z 256).value
    interior G x ∧ energy G x (direction G x z).value ≤ (1/64 : ℚ)^(2^(zeroSteps (rows G).length)) := by
  let z := Vector.replicate (dim G) (0 : ℚ)
  let start := (Schedule.startTarget G z 256).value
  let r := (rows G).length
  let factor := Newton.Schedule.factor .grow r
  let run := Schedule.run G factor (start,z) (zeroSteps r)
  have scale : Newton.scale (1/(256:ℚ)) z = z := by
    ext j hj
    simp [Newton.scale,z]
  have budget : Newton.Schedule.budget z ≤ (256:ℕ) := by
    simp [z,Newton.Schedule.budget,Newton.Schedule.squared,pairing]
  have center := Schedule.initialize_centered G z 256 budget
  change Schedule.Centered G (start, Newton.scale (1/(256:ℚ)) z) at center
  rw [scale] at center
  obtain ⟨hz,hi,he⟩ := exact_zero_run G factor start center (zeroSteps r)
  change run.value.2 = z at hz
  change energy G run.value.1 (direction G run.value.1 run.value.2).value ≤ _ at he
  rw [hz] at he
  have eq : (Prepared.pricePoint G z 256).value = run.value.1 := by
    rw [Prepared.pricePoint_value]
    change (Schedule.run G factor (start, Newton.scale (1/(256:ℚ)) z) (zeroSteps r)).value.1 = _
    rw [scale]
  change interior G (Prepared.pricePoint G z 256).value ∧
    energy G (Prepared.pricePoint G z 256).value (direction G (Prepared.pricePoint G z 256).value z).value ≤ _
  rw [eq]
  exact ⟨hi,he⟩

theorem sqrt_le_zeroSteps (r : ℕ) : r.sqrt ≤ zeroSteps r := by
  let target : ℚ := 4*((r:ℚ)+1)/(1/(256:ℚ))
  have large : (1:ℚ) < target := by
    dsimp only [target]
    norm_num
    linarith [show (0:ℚ) ≤ r by positivity]
  have ceil : (1:ℕ) < ⌈target⌉₊ := Nat.lt_ceil.mpr (by simpa using large)
  have log := Nat.clog_pos (by decide : 1<2) ceil
  change r.sqrt ≤ (100*(r.sqrt+1))*Nat.clog 2 ⌈target⌉₊
  have prod := Nat.mul_le_mul_left (100*(r.sqrt+1)) log
  omega

/-- One physical edge, six terminals, and `j^2` additional isolated
vertices suffice. The final unrounded edge length of the release pricing
call has more than `2^j - 4` binary denominator digits. -/
theorem prepared_witness_denominator (j : ℕ) :
    let G := witnessGraph (j^2)
    let v := (Prepared.pricePoint G (Vector.replicate (dim G) 0) 256).value
    2^j < (length G v (witnessEdge (j^2))).den.size + 4 := by
  let extra := j^2
  let G := witnessGraph extra
  let z := Vector.replicate (dim G) (0 : ℚ)
  let v := (Prepared.pricePoint G z 256).value
  let x := length G v (witnessEdge extra)
  let r := (rows G).length
  obtain ⟨hi,he⟩ := prepared_zero_energy G
  obtain ⟨lo,up,edge⟩ := edge_geometry extra v hi
  have bits := denominator_bits x lo up (zeroSteps r) (edge.trans he)
  have size : j^2 ≤ r := by
    dsimp only [r,G]
    rw [witness_row_count]
    dsimp only [extra]
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_sqrt'.mpr size).trans (sqrt_le_zeroSteps r))).trans_lt bits

private theorem exponential_dominates (C d : ℕ) :
    ∃ j : ℕ, C*(8+j^2)^d+4 ≤ 2^j := by
  let s := C+5*d+20
  let j := 2^(2*s)
  let k := s+(4+4*s)*d
  refine ⟨j,?_⟩
  have cp : C ≤ 2^s := by
    have h := Nat.lt_two_pow_self (n:=s)
    dsimp [s] at h ⊢
    omega
  have large : s+(4+4*s)*d+3 ≤ (s+1)^2 := by
    dsimp [s]
    nlinarith
  have sq : (s+1)^2 ≤ j := by
    have h : s+1 ≤ 2^s := Nat.lt_two_pow_self
    dsimp only [j]
    rw [Nat.mul_comm 2 s, pow_mul]
    exact Nat.pow_le_pow_left h 2
  have exp_le : k+3 ≤ j := large.trans sq
  have size : 8+j^2 ≤ 2^(4+4*s) := by
    have h : (j^2) = 2^(4*s) := by
      dsimp only [j]; rw [←pow_mul]; congr 1; omega
    rw [h, pow_add]
    have p := Nat.two_pow_pos (4*s)
    omega
  have param : C*(8+j^2)^d ≤ 2^k := by
    calc C*(8+j^2)^d ≤ (2:ℕ)^s*(2^(4+4*s))^d :=
           Nat.mul_le_mul cp (Nat.pow_le_pow_left size d)
         _ = 2^k := by dsimp only [k]; rw [pow_add (2:ℕ) s ((4+4*s)*d),pow_mul (2:ℕ) (4+4*s) d]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) exp_le)
  rw [pow_add]
  have p := Nat.two_pow_pos k
  omega

/-- On this explicit zero-capacity family, the denominator of an actual
pricing output exceeds every fixed polynomial in vertices plus edges. -/
theorem no_polynomial_denominator (C d : ℕ) :
    ∃ j : ℕ, let G := witnessGraph (j^2)
             let v := (Prepared.pricePoint G (Vector.replicate (dim G) 0) 256).value
             C*(1+G.nV+G.nE)^d < (length G v (witnessEdge (j^2))).den.size := by
  obtain ⟨j,hs⟩ := exponential_dominates C d
  refine ⟨j,?_⟩
  have bits := prepared_witness_denominator j
  dsimp only at bits ⊢
  have size : 1+(witnessGraph (j^2)).nV+(witnessGraph (j^2)).nE = 8+j^2 := by
    change 1+(6+j^2)+1 = 8+j^2
    omega
  rw [size]
  omega

end Multiflow.DoubleClique.ExactNewtonDenominator
