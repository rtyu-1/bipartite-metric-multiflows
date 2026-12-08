import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSchedule
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-! Precision of the exact arithmetic *between* two successive dyadic resets.
The bound below may be used at any prefix of a rounded phase. It includes
the starting numerator/denominator lengths and does not use heights from any
intervening unrounded Newton point as hypotheses. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule
open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open Newton.Schedule (State Phase factor block)
variable {n m : ℕ}

def stepInputBits (G : Network n m) (L i : ℕ) :=
  (dim G).size + geometryBits G + (i+1) * (block (rows G).length + 1).size + L + 6

private theorem fits_of_bits {x : ℚ} {L : ℕ} (hn : x.num.natAbs.size ≤ L)
    (hd : x.den.size ≤ L) : Fits L x := by
  constructor
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.size_le.mp hn).le
  · exact (Nat.size_le.mp hd).le

/-- The old position and the *new* objective really passed to CG fit the same
polynomial bit budget at every iteration, including the first iteration. -/
theorem phase_step_inputs (G : Network n m) (phase : Phase) (s : State (dim G))
    (center : Schedule.Centered G s) (L : ℕ)
    (x0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.1[j.val] ≤ L)
    (q0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.2[j.val] ≤ L) (i : ℕ) :
    let r := factor phase (rows G).length
    let z := run G r s i
    let q := Newton.scale r z.2
    let H := stepInputBits G L i
    interior G z.1 ∧ dim G ≤ 2^H ∧
      (∀ j : Fin (dim G), Fits H z.1[j.val]) ∧ (∀ j : Fin (dim G), Fits H q[j.val]) := by
  let R := (rows G).length
  let r := factor phase R
  let H := stepInputBits G L i
  let z := run G r s i
  have geom : (dim G).size ≤ H := by dsimp [H, stepInputBits]; omega
  have size0 : L ≤ H := by dsimp [H, stepInputBits]; omega
  have dimension := (Nat.lt_size_self (dim G)).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) geom)
  refine ⟨(run_centered G phase s center i).1, dimension, ?_, ?_⟩
  · intro j
    cases i with
    | zero =>
      exact fits_of_bits ((le_max_left ..).trans ((x0 j).trans size0))
        ((le_max_right ..).trans ((x0 j).trans size0))
    | succ k =>
      obtain ⟨a,b⟩ := run_position_bits G phase s center L q0 k j
      apply fits_of_bits (a.trans ?_) (b.trans ?_)
      all_goals
        dsimp only [stepInputBits]
        rw [Nat.add_mul (k+1) 1]
        omega
  · intro j
    have objEq : Newton.scale r z.2 = (Schedule.run G r s (i+1)).value.2 :=
      (run_objective G r s (i+1)).trans (Schedule.run_objective G r s (i+1)).symm
    change Fits H ((Newton.scale r z.2)[j.val])
    rw [objEq]
    obtain ⟨a,b⟩ := Schedule.run_objective_bits G phase s (i+1) j
    have hq := q0 j
    apply fits_of_bits
    all_goals dsimp only [H, r, R, stepInputBits, Schedule.coordinateBits] at *; omega

theorem phase_cg_trace (G : Network n m) (phase : Phase) (s : State (dim G))
    (center : Schedule.Centered G s) (L : ℕ)
    (x0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.1[j.val] ≤ L)
    (q0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.2[j.val] ≤ L)
    (i k : ℕ) (hk : k+1 ≤ dim G) :
    let r := factor phase (rows G).length
    let z := run G r s i
    let q := Newton.scale r z.2
    let rs := cgRows G z.1
    let h := Newton.realize rs
    let cg := Multiflow.AlgorithmArithmeticCG.TraceBits.run h (Newton.rhs rs q).value k
    let L' := systemBits (rows G).length (stepInputBits G L i)
    cg.rho ≠ 0 → Multiflow.AlgorithmArithmeticCG.TraceBits.StepTrace h cg
      (Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits (dim G) (dim G) L') := by
  obtain ⟨inter, dimBound, xBound, qBound⟩ := phase_step_inputs G phase s center L x0 q0 i
  exact pricing_cg_step_bits G _ _ _ k inter dimBound xBound qBound hk

/-- The last addition of the exact direction and the temporary rational
multiplied by the grid scale before taking a floor also have bounded height. -/
theorem phase_before_floor (G : Network n m) (phase : Phase) (s : State (dim G))
    (center : Schedule.Centered G s) (L : ℕ)
    (x0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.1[j.val] ≤ L)
    (q0 : ∀ j : Fin (dim G), Schedule.coordinateBits s.2[j.val] ≤ L)
    (i : ℕ) (j : Fin (dim G)) :
    let r := factor phase (rows G).length
    let z := run G r s i
    let q := Newton.scale r z.2
    let H := stepInputBits G L i
    let P := H + cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length H) + 1
    let y := (Newton.shift z.1 (direction G z.1 q).value)[j.val]
    let v := y * (BitRounding.scale (precisionUpper G q) : ℚ)
    Fits P y ∧ v.num.natAbs.size ≤ P + (geometryBits G + H + 1) + 1 ∧ v.den.size ≤ P+1 := by
  let r := factor phase (rows G).length
  let z := run G r s i
  let q := Newton.scale r z.2
  let H := stepInputBits G L i
  let P := H + cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length H) + 1
  let y := (Newton.shift z.1 (direction G z.1 q).value)[j.val]
  obtain ⟨inter, dimBound, xBound, qBound⟩ := phase_step_inputs G phase s center L x0 q0 i
  obtain ⟨dn,dd⟩ := direction_bit_size_of_input G z.1 q inter H dimBound xBound qBound j
  have sum : Fits P y := by
    simpa [y, Newton.shift, Multiflow.AlgorithmArithmeticCG.coordinates] using
      Fits.addends (xBound j) (fits_of_bits dn dd)
  have bits {a : ℚ} {h : ℕ} (ha : Fits h a) : a.num.natAbs ≤ 2^h := by
    have hh := ha.1
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have prec := precision_bound G q (H+1) (fun t =>
    (Nat.size_le_size (bits (qBound t))).trans_eq (Nat.size_pow (n := H)))
  obtain ⟨a,b⟩ := BitRounding.scaled_fraction_bits (precisionUpper G q) P P y (bits sum) sum.2
  exact ⟨sum, a.trans (Nat.succ_le_succ (Nat.add_le_add_left prec P)), b⟩


/-- Exact CG dot products, step coefficients and vector updates inside a
particular Newton direction, with the actual right-hand side and Hessian. -/
def CGTraceAt (G : Network n m) (x q : Vec (dim G)) (H : ℕ) : Prop :=
  let rs := cgRows G x
  let op := Newton.realize rs
  let rhs := (Newton.rhs rs q).value
  let bits := Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits (dim G) (dim G)
    (systemBits (rows G).length H)
  ∀ k, k+1 ≤ dim G →
    let cg := Multiflow.AlgorithmArithmeticCG.TraceBits.run op rhs k
    cg.rho ≠ 0 → Multiflow.AlgorithmArithmeticCG.TraceBits.StepTrace op cg bits

/-- Every Newton call in the two loops and at the change of objective has a
CG trace bounded from the input of the entire pricing call. This includes
the first iteration of each phase. -/
theorem pricePoint_all_cg_traces (G : Network n m) (p : Vec (dim G)) (B L : ℕ)
    (budgetOK : Newton.Schedule.budget p ≤ B)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L) :
    let R := (rows G).length
    let a := factor .decay R
    let b := factor .grow R
    let coldStart : State (dim G) := (start G, (seed G).value)
    let hotStart : State (dim G) := (startTarget G p B, Newton.scale (1/(B:ℚ)) p)
    let H := (dim G).size + callPositionBits G B L
    (∀ i, i+1 ≤ coolingSteps G →
      CGTraceAt G (run G a coldStart i).1 (Newton.scale a (run G a coldStart i).2) H) ∧
    CGTraceAt G (cold G).1 hotStart.2 H ∧
    (∀ i, i+1 ≤ pricingSteps G B →
      CGTraceAt G (run G b hotStart i).1 (Newton.scale b (run G b hotStart i).2) H) := by
  let W := callPositionBits G B L
  let H := (dim G).size + W
  let s : State (dim G) := (start G, (seed G).value)
  let u : State (dim G) := (startTarget G p B, Newton.scale (1/(B:ℚ)) p)
  have cw := pricePoint_all_position_bits G p B L budgetOK height
  have qw := pricePoint_all_objective_bits G p B L budgetOK height
  have cs : Schedule.Centered G s := ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩
  have us : Schedule.Centered G u := initialize_centered G p B budgetOK
  have proof (x q : Vec (dim G)) (inter : interior G x)
      (wx : ∀ j : Fin (dim G), Schedule.coordinateBits x[j.val] ≤ W)
      (wq : ∀ j : Fin (dim G), Schedule.coordinateBits q[j.val] ≤ W) : CGTraceAt G x q H := by
    let bound (v : Vec (dim G)) (h : ∀ j : Fin (dim G), Schedule.coordinateBits v[j.val] ≤ W) :=
      fun j : Fin (dim G) => fits_of_bits (L := H)
        ((le_max_left ..).trans ((h j).trans (Nat.le_add_left _ _)))
        ((le_max_right ..).trans ((h j).trans (Nat.le_add_left _ _)))
    have dimension : dim G ≤ 2^H := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))
    exact fun k hk => pricing_cg_step_bits G x q H k inter dimension (bound x wx) (bound q wq) hk
  refine ⟨fun i hi => proof _ _ (run_centered G .decay s cs i).1
    (cw.1 i (by omega)) (qw.1 (i+1) hi), ?_,
    fun i hi => proof _ _ (run_centered G .grow u us i).1 (cw.2 i (by omega)) (qw.2 (i+1) hi)⟩
  exact proof _ _ (cold_spec G).1.1 (cw.1 _ le_rfl) (qw.2 0 (Nat.zero_le _))

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule
