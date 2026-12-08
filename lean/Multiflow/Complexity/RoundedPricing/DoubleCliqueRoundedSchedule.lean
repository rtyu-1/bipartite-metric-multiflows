import Multiflow.Complexity.Pricing.DoubleCliqueBarrierPrecision
import Multiflow.Complexity.Rounding.DoubleCliqueScheduleBitSize
import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize

/-! The rounded path-following algorithm for the bounded pricing LP. It begins
at the physical all-fours point, cools the auxiliary objective, switches to
the prescribed target, and follows it until the additive pricing gap is below
one half. Every Newton update, including the change of objective, passes on
the rounded coordinates. -/

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule

open Multiflow.AlgorithmArithmeticSparse
open Newton.Schedule (State Phase factor change rate rate_spec steps target_grow
  target_decay scale_scale factor_pos squared budget budget_pos small_scaled)

open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule.coordinateBits_mul
  from Multiflow.Complexity.Rounding.DoubleCliqueScheduleBitSize

variable {n m : ℕ}

def advance (G : Network n m) (r : ℚ) (s : State (dim G)) : State (dim G) :=
  let q := Newton.scale r s.2
  let y := Newton.shift s.1 (direction G s.1 q).value
  (snap G q y, q)

def run (G : Network n m) (r : ℚ) (s : State (dim G)) : ℕ → State (dim G)
  | 0 => s
  | i + 1 => advance G r (run G r s i)

private theorem change_bounds (phase : Phase) (k : ℕ) :
    -(1/8 : ℚ) ≤ change phase k ∧ change phase k ≤ 1/8 ∧
      (change phase k)^2 * k ≤ (1/64 : ℚ) := by
  have h := rate_spec k
  cases phase <;> dsimp [change] <;> refine ⟨?_, ?_, ?_⟩
  all_goals try simp only [neg_sq]
  all_goals linarith [h.1, h.2.1, h.2.2]

theorem advance_centered (G : Network n m) (phase : Phase) (s : State (dim G))
    (hs : Schedule.Centered G s) :
    Schedule.Centered G (advance G (factor phase (rows G).length) s) := by
  let k := (rows G).length
  let a := change phase k
  obtain ⟨lo, hi, speed⟩ := change_bounds phase k
  let q := Newton.scale (1+a) s.2
  let y := Newton.shift s.1 (direction G s.1 q).value
  have hy := short_step G hs.1 s.2 hs.2 a lo hi speed
  exact rounded_short_step G hs.1 s.2 hs.2 a lo hi speed (snapError G q y)
    (snap_energy G hy.1 q hy.2)

theorem run_centered (G : Network n m) (phase : Phase) (s : State (dim G))
    (h : Schedule.Centered G s) (i : ℕ) :
    Schedule.Centered G (run G (factor phase (rows G).length) s i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact advance_centered G phase _ ih

theorem run_objective (G : Network n m) (r : ℚ) (s : State (dim G)) (i : ℕ) :
    (run G r s i).2 = Newton.scale (r^i) s.2 := by
  induction i with
  | zero =>
    change s.2 = Newton.scale (r^0) s.2
    ext j hj
    simp [Newton.scale]
  | succ i ih =>
    change Newton.scale r (run G r s i).2 = _
    rw [ih, scale_scale, pow_succ']

/-- The precision budget only adds a logarithmic contribution from the
actual dimension and number of inequalities to the current objective height. -/
def geometryBits (G : Network n m) : ℕ :=
  (96 * ((rows G).length + 1) * (8 * dim G + 3 * (rows G).length + 1)).size

theorem precision_bound (G : Network n m) (q : Vec (dim G)) (L : ℕ)
    (height : ∀ j : Fin (dim G), q[j.val].num.natAbs.size ≤ L) :
    precisionUpper G q ≤ geometryBits G + L := by
  let R := (rows G).length
  let d := dim G
  let Q := 2^L
  have qpos : 1 ≤ Q := Nat.one_le_two_pow
  have mass : numeratorMass q ≤ d * Q := by
    have term (j : Fin (dim G)) : q[j.val].num.natAbs ≤ Q := (Nat.size_le.mp (height j)).le
    simpa [numeratorMass, d] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => term j)
  have slack : inverseSlackBudget G q ≤ (8*d + 3*R + 1)*Q := by
    change 8 * numeratorMass q + 3*R + 1 ≤ _
    have h := Nat.mul_le_mul_left (3*R+1) qpos
    rw [Nat.mul_one] at h
    nlinarith only [h, mass]
  apply Nat.size_le.mpr
  let C := 96 * (R+1) * (8*d + 3*R + 1)
  calc
    96 * (R + 1) * inverseSlackBudget G q ≤ C*Q := by
      rw [show C*Q = 96*(R+1)*((8*d+3*R+1)*Q) by dsimp only [C]; ring]
      exact Nat.mul_le_mul_left _ slack
    _ < 2^(geometryBits G + L) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) qpos

/-- Every positive prefix of a phase carries a dyadic position. Its reduced
numerator and denominator have size linear in the step index and in the bit
size of the starting objective. The initial position enters only through its
centering invariant, so its own denominator is never accumulated. -/
theorem run_position_bits (G : Network n m) (phase : Phase) (s : State (dim G))
    (center : Schedule.Centered G s) (L : ℕ)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits s.2[j.val] ≤ L)
    (i : ℕ) (j : Fin (dim G)) :
    let R := (rows G).length
    let z := (run G (factor phase R) s (i+1)).1[j.val]
    let B := geometryBits G + (i+1) * (Newton.Schedule.block R + 1).size + L
    z.num.natAbs.size ≤ B+5 ∧ z.den.size ≤ B+2 := by
  let R := (rows G).length
  let r := factor phase R
  let prev := run G r s i
  let q := Newton.scale r prev.2
  let y := Newton.shift prev.1 (direction G prev.1 q).value
  have prevC : Schedule.Centered G prev := run_centered G phase s center i
  let a := change phase R
  obtain ⟨lo, hi, speed⟩ := change_bounds phase R
  have yin : interior G y := (short_step G prevC.1 _ prevC.2 a lo hi speed).1
  let T := (i+1) * (Newton.Schedule.block R + 1).size
  have objEq : q = (Schedule.run G r s (i+1)).value.2 :=
    (run_objective G r s (i+1)).trans (Schedule.run_objective G r s (i+1)).symm
  have obj (j : Fin (dim G)) : q[j.val].num.natAbs.size ≤ T + L + 1 := by
    rw [objEq]
    have hn := (Schedule.run_objective_bits G phase s (i+1) j).1
    exact hn.trans (Nat.succ_le_succ (Nat.add_le_add_left (height j) T))
  have prec := precision_bound G q (T+L+1) obj
  have bounds := snap_bits G yin q j
  change (snap G q y)[j.val].num.natAbs.size ≤ _ ∧ (snap G q y)[j.val].den.size ≤ _
  change _ ≤ geometryBits G + T + L + 5 ∧ _ ≤ geometryBits G + T + L + 2
  omega

def cold (G : Network n m) : State (dim G) :=
  let r := (rows G).length
  run G (factor .decay r) (start G, (seed G).value) (steps r (coolingRatio G))

theorem cold_spec (G : Network n m) :
    Schedule.Centered G (cold G) ∧ squared (cold G).2 ≤ 1/65536 := by
  let a := (seed G).value
  let r := (rows G).length
  let R : ℚ := coolingRatio G
  let s : State (dim G) := (start G, a)
  have b : budget a ≤ R := seed_bound G
  have startCentered : Schedule.Centered G s :=
    ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩
  refine ⟨run_centered G .decay s startCentered _, ?_⟩
  change squared (run G (factor .decay r) s (steps r R)).2 ≤ _
  rw [run_objective]
  apply small_scaled _ (pow_nonneg (factor_pos .decay r).le _)
  exact (target_decay r R ((budget_pos a).trans_le b)).trans (one_div_le_one_div_of_le (budget_pos _) b)

def startTarget (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Vec (dim G) :=
  let q := Newton.scale (1 / (B : ℚ)) p
  let y := (recenter G (cold G).1 q).value
  snap G q y

theorem initialize_centered (G : Network n m) (p : Vec (dim G)) (B : ℕ)
    (bound : budget p ≤ B) :
    Schedule.Centered G (startTarget G p B, Newton.scale (1 / (B : ℚ)) p) := by
  let q := Newton.scale (1 / (B : ℚ)) p
  let y := (recenter G (cold G).1 q).value
  have h := cold_spec G
  have pos : 0 < (B : ℚ) := (budget_pos p).trans_le bound
  have small : squared q ≤ 1/65536 :=
    small_scaled _ (one_div_pos.mpr pos).le (one_div_le_one_div_of_le (budget_pos p) bound)
  have exactStep := recenter_scaled G h.1.1 h.1.2 h.2 small
  exact rounded_recenter_scaled G h.1.1 h.1.2 h.2 small (snapError G q y)
    (snap_energy G exactStep.1 q exactStep.2)

def pricePhase (G : Network n m) (c x : Vec (dim G)) (t₀ : ℚ) : State (dim G) :=
  let r := (rows G).length
  run G (factor .grow r) (x, Newton.scale t₀ c) (steps r (4*((r:ℚ)+1)/t₀))

theorem run_price (G : Network n m) (c x : Vec (dim G)) (t₀ : ℚ)
    (pos : 0 < t₀) (h : Schedule.Centered G (x, Newton.scale t₀ c)) :
    let y := (pricePhase G c x t₀).1
    interior G y ∧ ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → pairing y c - pairing w c < 1/2 := by
  let r := (rows G).length
  let a := factor .grow r
  let s : State (dim G) := (x, Newton.scale t₀ c)
  let i := steps r (4*((r:ℚ)+1)/t₀)
  let z := run G a s i
  have hz : Schedule.Centered G z := run_centered G .grow s h i
  have objective_id : z.2 = Newton.scale (a^i*t₀) c :=
    (run_objective G a s i).trans (scale_scale _ _ _)
  have high : 4*((r:ℚ)+1) ≤ a^i*t₀ := (div_le_iff₀ pos).mp (target_grow r _)
  refine ⟨hz.1, fun w feas => ?_⟩
  apply scaled_gap_lt_half G hz.1 c w feas (a^i*t₀) (by change 3*(r:ℚ) < _; linarith)
  rw [← objective_id]
  exact hz.2

/-- Pricing from the original graph, including initialization and both rounded phases. -/
def pricePoint (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Vec (dim G) :=
  (pricePhase G p (startTarget G p B) (1/(B:ℚ))).1

theorem pricePoint_gap (G : Network n m) (p : Vec (dim G)) (B : ℕ) (bound : budget p ≤ B) :
    let x := pricePoint G p B
    interior G x ∧ ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → pairing x p - pairing w p < 1/2 :=
  run_price G p _ _ (one_div_pos.mpr ((budget_pos p).trans_le bound))
    (initialize_centered G p B bound)

/-- Bit height of the auxiliary objective computed at the all-fours point. -/
def seedBits (G : Network n m) :=
  systemBits (rows G).length ((dim G).size+3) + 1

theorem seed_bits (G : Network n m) (j : Fin (dim G)) :
    Schedule.coordinateBits (seed G).value[j.val] ≤ seedBits G := by
  let L := (dim G).size + 3
  have dimBound : dim G ≤ 2^L :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [L]; omega))
  have hx : ∀ a : Fin (dim G), Multiflow.AlgorithmArithmeticCG.Fits L (start G)[a.val] := by
    intro a
    apply Multiflow.AlgorithmArithmeticCG.Fits.widen (a := 3) _ (by dsimp only [L]; omega)
    norm_num [start, Multiflow.AlgorithmArithmeticCG.Fits]
  let z : Vec (dim G) := Vector.replicate _ 0
  have hz : ∀ a : Fin (dim G), Multiflow.AlgorithmArithmeticCG.Fits L z[a.val] := by
    intro a
    apply Multiflow.AlgorithmArithmeticCG.Fits.widen (a := 0) _ (Nat.zero_le _)
    norm_num [z, Multiflow.AlgorithmArithmeticCG.Fits]
  have sys := (systemFits_of_input G (start G) z L dimBound hx hz).2.2 j
  have actual : Multiflow.AlgorithmArithmeticCG.Fits (systemBits (rows G).length L)
      (seed G).value[j.val] := by
    simpa only [seed, Work.bind, (prepare_spec (start G) _).1, cgRows, z,
      Multiflow.AlgorithmArithmeticCG.coordinates] using sys
  have num : (seed G).value[j.val].num.natAbs ≤ 2^(systemBits (rows G).length L) := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using actual.1 :
      (((seed G).value[j.val].num.natAbs : ℕ) : ℤ) ≤ (2:ℤ)^(systemBits (rows G).length L))
  have hb := Nat.size_le_size num
  have hd := Nat.size_le_size actual.2
  simp only [Nat.size_pow] at hb hd
  exact max_le hb hd

def coolingSteps (G : Network n m) : ℕ := steps (rows G).length (coolingRatio G)

def pricingSteps (G : Network n m) (B : ℕ) : ℕ :=
  steps (rows G).length (4*(((rows G).length:ℚ)+1)/(1/(B:ℚ)))

/-- Common phase step bound. Only the binary length of B enters. -/
def phaseStepBound (G : Network n m) (B : ℕ) : ℕ :=
  let R := (rows G).length
  Newton.Schedule.block R * ((coolingRatio G).size + (4*(R+1)).size + B.size)

theorem phase_steps_bound (G : Network n m) (B : ℕ) :
    coolingSteps G + pricingSteps G B ≤ phaseStepBound G B := by
  let R := (rows G).length
  let b := Newton.Schedule.block R
  let v := 4*(R+1)
  have cold : Nat.clog 2 (coolingRatio G) ≤ (coolingRatio G).size :=
    (Nat.le_pow_iff_clog_le (by decide)).mp (Nat.lt_size_self _).le
  have m := Nat.mul_le_mul (Nat.lt_size_self v).le (Nat.lt_size_self B).le
  rw [← pow_add] at m
  have hot : Nat.clog 2 (v*B) ≤ v.size+B.size := (Nat.le_pow_iff_clog_le (by decide)).mp m
  have ratio : 4*((R:ℚ)+1)/(1/(B:ℚ)) = (↑(v*B) : ℚ) := by
    simp [v, div_div_eq_mul_div]
  change b * Nat.clog 2 ⌈(coolingRatio G : ℚ)⌉₊ +
      b * Nat.clog 2 ⌈4*((R:ℚ)+1)/(1/(B:ℚ))⌉₊ ≤ b * _
  rw [ratio, Nat.ceil_natCast, Nat.ceil_natCast, ← Nat.mul_add]
  exact Nat.mul_le_mul_left b (by dsimp only [v, R] at *; omega)

/-- A single bound for position coordinates throughout cooling, the switch, and
pricing; L bounds the bit heights of the given objective coordinates. -/
def callPositionBits (G : Network n m) (B L : ℕ) : ℕ :=
  geometryBits G + phaseStepBound G B * (Newton.Schedule.block (rows G).length + 1).size
    + seedBits G + B.size + L + 7

private theorem cold_prefix_position_bits (G : Network n m) (B L i : ℕ) (j : Fin (dim G))
    (hi : i ≤ coolingSteps G) :
    let r := factor .decay (rows G).length
    Schedule.coordinateBits (run G r (start G, (seed G).value) i).1[j.val] ≤ callPositionBits G B L := by
  let R := (rows G).length
  have sCenter : Schedule.Centered G (start G, (seed G).value) :=
    ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩
  cases i with
  | zero =>
    change Schedule.coordinateBits (start G)[j.val] ≤ _
    norm_num [Schedule.coordinateBits, start, callPositionBits]
    have : Nat.size 4 ≤ 3 := Nat.size_le.mpr (by norm_num)
    omega
  | succ i =>
    have hb := run_position_bits G .decay _ sCenter (seedBits G) (seed_bits G) i j
    have h' : i+1 ≤ phaseStepBound G B := le_trans hi ((Nat.le_add_right _ _).trans (phase_steps_bound G B))
    have hmul := Nat.mul_le_mul_right (Newton.Schedule.block R+1).size h'
    change max _ _ ≤ _
    apply max_le <;> dsimp only [callPositionBits, R] at * <;> omega

private theorem pricing_prefix_position_bits (G : Network n m) (p : Vec (dim G))
    (B L i : ℕ) (j : Fin (dim G)) (budgetOK : budget p ≤ B)
    (scaledHeight : ∀ j : Fin (dim G),
      Schedule.coordinateBits (Newton.scale (1/(B:ℚ)) p)[j.val] ≤ B.size+L+1)
    (hi : i ≤ pricingSteps G B) :
    let R := (rows G).length
    let q := Newton.scale (1/(B:ℚ)) p
    let s : State (dim G) := (startTarget G p B, q)
    Schedule.coordinateBits (run G (factor .grow R) s i).1[j.val] ≤ callPositionBits G B L := by
  let R := (rows G).length
  let q := Newton.scale (1/(B:ℚ)) p
  let s : State (dim G) := (startTarget G p B, q)
  cases i with
  | zero =>
    let y := (recenter G (cold G).1 q).value
    have h := cold_spec G
    have pos : 0 < (B : ℚ) := (budget_pos p).trans_le budgetOK
    have small : squared q ≤ 1/65536 := small_scaled _ (one_div_pos.mpr pos).le
      (one_div_le_one_div_of_le (budget_pos p) budgetOK)
    have yin : interior G y := (recenter_scaled G h.1.1 h.1.2 h.2 small).1
    have b := snap_bits G yin q j
    have prec := precision_bound G q (B.size+L+1)
      (fun j => (le_max_left _ _).trans (scaledHeight j))
    change max (snap G q y)[j.val].num.natAbs.size (snap G q y)[j.val].den.size ≤ _
    apply max_le <;> dsimp only [callPositionBits] at * <;> omega
  | succ i =>
    have hb := run_position_bits G .grow s (initialize_centered G p B budgetOK)
      (B.size+L+1) scaledHeight i j
    have h' : i+1 ≤ phaseStepBound G B := le_trans hi ((Nat.le_add_left _ _).trans (phase_steps_bound G B))
    have hmul := Nat.mul_le_mul_right (Newton.Schedule.block R+1).size h'
    change max _ _ ≤ _
    apply max_le <;> dsimp only [callPositionBits, R, s, q] at * <;> omega

private theorem scaled_objective_bits (G : Network n m) (p : Vec (dim G))
    (B L : ℕ) (budgetOK : budget p ≤ B)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L)
    (k : Fin (dim G)) : Schedule.coordinateBits (Newton.scale (1/(B:ℚ)) p)[k.val] ≤ B.size+L+1 := by
  simp only [Newton.scale, Vector.getElem_ofFn]
  have pos : 0 < (B:ℚ) := (budget_pos p).trans_le budgetOK
  have bn : 0 < B := by exact_mod_cast pos
  have a : Schedule.coordinateBits (1/(B:ℚ)) ≤ B.size + 1 := by
    simp only [Schedule.coordinateBits, one_div, Rat.inv_natCast_num_of_pos bn,
      Rat.inv_natCast_den_of_pos bn]
    norm_num
  exact (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule.coordinateBits_mul _ _).trans (by linarith [height k])

/-- All positions in a single complete pricing call, including the input of
each phase and the rounded switch, have a uniform polynomial encoding bound
in the graph parameters and the supplied objective's encoding length. -/
theorem pricePoint_all_position_bits (G : Network n m) (p : Vec (dim G))
    (B L : ℕ) (budgetOK : budget p ≤ B)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L) :
    let R := (rows G).length
    let coldStart : State (dim G) := (start G, (seed G).value)
    let hotStart : State (dim G) := (startTarget G p B, Newton.scale (1/(B:ℚ)) p)
    (∀ i ≤ coolingSteps G, ∀ j : Fin (dim G),
      Schedule.coordinateBits (run G (factor .decay R) coldStart i).1[j.val] ≤ callPositionBits G B L) ∧
    (∀ i ≤ pricingSteps G B, ∀ j : Fin (dim G),
      Schedule.coordinateBits (run G (factor .grow R) hotStart i).1[j.val] ≤ callPositionBits G B L) := by
  refine ⟨fun i hi j => cold_prefix_position_bits G B L i j hi, ?_⟩
  intro i hi j
  apply pricing_prefix_position_bits G p B L i j budgetOK _ hi
  exact scaled_objective_bits G p B L budgetOK height

private theorem prefix_objective_bits (G : Network n m) (phase : Phase)
    (s : State (dim G)) (H i : ℕ)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits s.2[j.val] ≤ H)
    (j : Fin (dim G)) :
    let R := (rows G).length
    Schedule.coordinateBits (run G (factor phase R) s i).2[j.val] ≤
      i * (Newton.Schedule.block R+1).size + H + 1 := by
  let r := factor phase (rows G).length
  have eqn : (run G r s i).2 = (Schedule.run G r s i).value.2 :=
    (run_objective G r s i).trans (Schedule.run_objective G r s i).symm
  change Schedule.coordinateBits (run G r s i).2[j.val] ≤ _
  rw [eqn]
  obtain ⟨hn, hd⟩ := Schedule.run_objective_bits G phase s i j
  apply max_le <;> first | exact hn.trans (Nat.succ_le_succ (Nat.add_le_add_left (height j) _))
                         | exact hd.trans (Nat.succ_le_succ (Nat.add_le_add_left (height j) _))

/-- The objective coordinates carried by every state in the same invocation.
Together with the position bound, this controls both inputs to the Newton
direction solve at each iteration, including the scaled objective of the next
iteration. -/
theorem pricePoint_all_objective_bits (G : Network n m) (p : Vec (dim G))
    (B L : ℕ) (budgetOK : budget p ≤ B)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L) :
    let R := (rows G).length
    let coldStart : State (dim G) := (start G, (seed G).value)
    let hotStart : State (dim G) := (startTarget G p B, Newton.scale (1/(B:ℚ)) p)
    (∀ i ≤ coolingSteps G, ∀ j : Fin (dim G),
      Schedule.coordinateBits (run G (factor .decay R) coldStart i).2[j.val] ≤ callPositionBits G B L) ∧
    (∀ i ≤ pricingSteps G B, ∀ j : Fin (dim G),
      Schedule.coordinateBits (run G (factor .grow R) hotStart i).2[j.val] ≤ callPositionBits G B L) := by
  let k := (Newton.Schedule.block (rows G).length + 1).size
  constructor
  · intro i hi j
    have b := prefix_objective_bits G .decay (start G, (seed G).value) (seedBits G) i (seed_bits G) j
    have hi' : i ≤ phaseStepBound G B :=
      hi.trans ((Nat.le_add_right _ _).trans (phase_steps_bound G B))
    exact b.trans (by dsimp only [callPositionBits]; have h := Nat.mul_le_mul_right k hi'; dsimp [k] at h; omega)
  · intro i hi j
    have scaled := scaled_objective_bits G p B L budgetOK height
    have b := prefix_objective_bits G .grow (startTarget G p B, Newton.scale (1/(B:ℚ)) p)
      (B.size+L+1) i scaled j
    have hi' : i ≤ phaseStepBound G B :=
      hi.trans ((Nat.le_add_left _ _).trans (phase_steps_bound G B))
    exact b.trans (by dsimp only [callPositionBits]; have h := Nat.mul_le_mul_right k hi'; dsimp [k] at h; omega)

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule
