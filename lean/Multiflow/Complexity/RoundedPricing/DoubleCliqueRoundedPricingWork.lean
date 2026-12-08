import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSchedule

/-! Rational operations and comparisons in the rounded pricing algorithm.
All coordinate resets below use the actual comparison bisection. The precision
metadata (a function of the stored reduced numerators, integers and their binary
lengths) is separate from the rational instructions counted here. -/

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedWork

open Multiflow.AlgorithmArithmeticSparse
open Newton.Schedule (State Phase factor steps budget)
open RoundedSchedule (coolingSteps pricingSteps phaseStepBound geometryBits callPositionBits)
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule.change_bounds
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSchedule

variable {n m : ℕ}

/-- All coordinates pass through the same number of bisections. The input is
in the open box at every call reached from a valid initial pricing state. -/
def reset (G : Network n m) (q x : Vec (dim G)) : Work (Vec (dim G)) :=
  let K := precisionUpper G q
  let digits := Vector.ofFn fun i : Fin (dim G) => BitRounding.Bisection.snap K x[i.val]
  ⟨digits.map Work.value, ∑ i : Fin (dim G), digits[i.val].ops⟩

theorem reset_ops (G : Network n m) (q x : Vec (dim G)) :
    (reset G q x).ops = dim G * (3*(precisionUpper G q + 3)) := by
  simp [reset, BitRounding.Bisection.snap_ops]

theorem reset_value (G : Network n m) {x : Vec (dim G)} (h : interior G x)
    (q : Vec (dim G)) : (reset G q x).value = snap G q x := by
  apply Vector.ext
  intro j hj
  let i : Fin (dim G) := ⟨j,hj⟩
  have hx := coordinate_box G h i
  change (reset G q x).value[i.val] = (snap G q x)[i.val]
  rw [snap_coord]
  simpa only [reset, Vector.getElem_map, Vector.getElem_ofFn] using
    BitRounding.Bisection.snap_eq_roundDown (precisionUpper G q) x[i.val] hx.1.le hx.2

/-- One charged addition of the Newton direction, followed by the grid reset. -/
def update (G : Network n m) (x q : Vec (dim G)) : Work (Vec (dim G)) :=
  (recenter G x q).bind (reset G q)

def quadratic (G : Network n m) := 81*((1+k n m)*(1+G.nV+G.nE))^2

theorem update_ops (G : Network n m) (x q : Vec (dim G)) :
    (update G x q).ops ≤ quadratic G + dim G + dim G*(3*(precisionUpper G q+3)) := by
  change (direction G x q).ops + dim G + (reset G q (recenter G x q).value).ops ≤ _
  rw [reset_ops]
  have h : (direction G x q).ops ≤ quadratic G := direction_quadratic G x q
  omega

def advance (G : Network n m) (r : ℚ) (s : State (dim G)) : Work (State (dim G)) :=
  let q := Newton.scale r s.2
  let z := update G s.1 q
  ⟨(z.value,q), dim G+z.ops⟩

theorem advance_value (G : Network n m) (phase : Phase) (s : State (dim G))
    (hs : Schedule.Centered G s) :
    (advance G (factor phase (rows G).length) s).value =
      RoundedSchedule.advance G (factor phase (rows G).length) s := by
  let R := (rows G).length
  let a := Newton.Schedule.change phase R
  let q := Newton.scale (1+a) s.2
  obtain ⟨lo, hi, speed⟩ :=
    Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule.change_bounds phase R
  have inter := (short_step G hs.1 s.2 hs.2 a lo hi speed).1
  exact congrArg (fun z => (z,q)) (reset_value G inter q)

def run (G : Network n m) (r : ℚ) (s : State (dim G)) : ℕ → Work (State (dim G))
  | 0 => ⟨s,0⟩
  | i+1 => (run G r s i).bind (advance G r)

theorem run_value (G : Network n m) (phase : Phase) (s : State (dim G))
    (hs : Schedule.Centered G s) (i : ℕ) :
    let r := factor phase (rows G).length
    (run G r s i).value = RoundedSchedule.run G r s i := by
  let r := factor phase (rows G).length
  induction i with
  | zero => rfl
  | succ i ih =>
    change (advance G r (run G r s i).value).value =
      RoundedSchedule.advance G r (RoundedSchedule.run G r s i)
    rw [ih]
    exact advance_value G phase _ (RoundedSchedule.run_centered G phase s hs i)

def stepBudget (G : Network n m) (K : ℕ) :=
  2*dim G + quadratic G + dim G*(3*(K+3))

theorem run_ops (G : Network n m) (phase : Phase) (s : State (dim G))
    (hs : Schedule.Centered G s) (j K : ℕ)
    (hK : ∀ i ≤ j, precisionUpper G
      (RoundedSchedule.run G (factor phase (rows G).length) s i).2 ≤ K) :
    (run G (factor phase (rows G).length) s j).ops ≤ j * stepBudget G K := by
  let r := factor phase (rows G).length
  induction j with
  | zero => simp [run]
  | succ j ih =>
    let q := Newton.scale r (RoundedSchedule.run G r s j).2
    have earlier := ih (fun i hi => hK i (Nat.le_succ_of_le hi))
    have prec : precisionUpper G q ≤ K := hK (j+1) le_rfl
    have thisStep : (advance G r (run G r s j).value).ops ≤ stepBudget G K := by
      rw [run_value G phase s hs]
      have updateCost := update_ops G (RoundedSchedule.run G r s j).1 q
      have digits := Nat.mul_le_mul_left (dim G) (Nat.mul_le_mul_left 3 (Nat.add_le_add_right prec 3))
      change dim G + (update G _ q).ops ≤ _
      unfold stepBudget
      dsimp only [r] at updateCost
      omega
    change (run G r s j).ops + (advance G r (run G r s j).value).ops ≤ _
    rw [Nat.succ_mul]
    exact Nat.add_le_add earlier thisStep

def cold (G : Network n m) : Work (State (dim G)) :=
  (seed G).bind fun a =>
    run G (factor .decay (rows G).length) (start G, a) (coolingSteps G)

private theorem start_centered (G : Network n m) :
    Schedule.Centered G (start G, (seed G).value) :=
  ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩

theorem cold_value (G : Network n m) : (cold G).value = RoundedSchedule.cold G :=
  run_value G .decay _ (start_centered G) _

def startTarget (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Work (Vec (dim G)) :=
  (cold G).bind fun s =>
    let q := Newton.scale (1/(B:ℚ)) p
    let w := update G s.1 q
    ⟨w.value,1+dim G+w.ops⟩

theorem startTarget_value (G : Network n m) (p : Vec (dim G)) (B : ℕ) (hB : budget p ≤ B) :
    (startTarget G p B).value = RoundedSchedule.startTarget G p B := by
  let q := Newton.scale (1/(B:ℚ)) p
  have h := RoundedSchedule.cold_spec G
  have pos : 0 < (B:ℚ) := (Newton.Schedule.budget_pos p).trans_le hB
  have hq : Newton.Schedule.squared q ≤ 1/65536 :=
    Newton.Schedule.small_scaled _ (one_div_pos.mpr pos).le
      (one_div_le_one_div_of_le (Newton.Schedule.budget_pos p) hB)
  have inter := (recenter_scaled G h.1.1 h.1.2 h.2 hq).1
  change (reset G q (recenter G (cold G).value.1 q).value).value = _
  rw [cold_value]
  exact reset_value G inter q

def pricePoint (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Work (Vec (dim G)) :=
  (startTarget G p B).bind fun x =>
    let q := Newton.scale (1/(B:ℚ)) p
    let z := run G (factor .grow (rows G).length) (x,q) (pricingSteps G B)
    ⟨z.value.1,1+dim G+z.ops⟩

theorem pricePoint_value (G : Network n m) (p : Vec (dim G)) (B : ℕ) (hB : budget p ≤ B) :
    (pricePoint G p B).value = RoundedSchedule.pricePoint G p B := by
  let q := Newton.scale (1/(B:ℚ)) p
  change (run G _ ((startTarget G p B).value,q) _).value.1 = _
  rw [startTarget_value G p B hB]
  exact congrArg Prod.fst (run_value G .grow _
    (RoundedSchedule.initialize_centered G p B hB) _)

def callBudget (G : Network n m) (B L : ℕ) :=
  let K := geometryBits G + callPositionBits G B L
  2+4*dim G+8*(rows G).length+quadratic G+dim G*(3*(K+3))+
    phaseStepBound G B * stepBudget G K

theorem pricePoint_ops (G : Network n m) (p : Vec (dim G)) (B L : ℕ)
    (hB : budget p ≤ B) (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L) :
    (pricePoint G p B).ops ≤ callBudget G B L := by
  let R := (rows G).length
  let d := dim G
  let q := Newton.scale (1/(B:ℚ)) p
  let i := coolingSteps G
  let j := pricingSteps G B
  let K := geometryBits G + callPositionBits G B L
  let hotStart : State d := (RoundedSchedule.startTarget G p B,q)
  let coldStart : State d := (start G, (seed G).value)
  have hb := RoundedSchedule.pricePoint_all_objective_bits G p B L hB height
  have coldK (a : ℕ) (h : a ≤ i) :
      precisionUpper G (RoundedSchedule.run G (factor .decay R) coldStart a).2 ≤ K :=
    RoundedSchedule.precision_bound G _ _ (fun t => (le_max_left _ _).trans (hb.1 a h t))
  have hotK (a : ℕ) (h : a ≤ j) :
      precisionUpper G (RoundedSchedule.run G (factor .grow R) hotStart a).2 ≤ K :=
    RoundedSchedule.precision_bound G _ _ (fun t => (le_max_left _ _).trans (hb.2 a h t))
  have ac : (seed G).ops ≤ d+8*R := seed_ops G
  have coldWork : (cold G).ops ≤ d+8*R+i*stepBudget G K :=
    Nat.add_le_add ac (run_ops G .decay coldStart (start_centered G) i K coldK)
  have prec : precisionUpper G q ≤ K := hotK 0 (Nat.zero_le _)
  have switch := update_ops G (RoundedSchedule.cold G).1 q
  have digits := Nat.mul_le_mul_left d (Nat.mul_le_mul_left 3 (Nat.add_le_add_right prec 3))
  have finalWork := run_ops G .grow hotStart (RoundedSchedule.initialize_centered G p B hB) j K hotK
  have phases := Nat.mul_le_mul_right (stepBudget G K) (RoundedSchedule.phase_steps_bound G B)
  change (cold G).ops + (1+d+(update G (cold G).value.1 q).ops) +
      (1+d+(run G (factor .grow R) ((startTarget G p B).value,q) j).ops) ≤ _
  rw [cold_value, startTarget_value G p B hB]
  change _ ≤ 2+4*d+8*R+quadratic G+d*(3*(K+3))+phaseStepBound G B * stepBudget G K
  change (i+j)*stepBudget G K ≤ _ at phases
  rw [Nat.add_mul] at phases
  dsimp only [hotStart] at finalWork
  dsimp only [d, R] at *
  omega

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedWork
