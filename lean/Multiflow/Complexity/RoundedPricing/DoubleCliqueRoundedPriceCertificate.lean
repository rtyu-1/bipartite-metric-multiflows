import Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-! Read the physical minimizing label and exact stationary row multipliers
from the same rounded Newton endpoint. -/

namespace Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate

open Multiflow.AlgorithmArithmeticSparse
open SparseNewton SparseNewton.Barrier SparseValue Island Island.EdgePriceQuery
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private finalScale weights weights_get from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers

variable {n m : ℕ} {G : Network n m}

theorem last_state (G : Network n m) (p : Vec (dim G)) (B : ℕ)
    (bound : Newton.Schedule.budget p ≤ B) :
    let x := RoundedSchedule.pricePoint G p B
    let r := (rows G).length
    let t := finalScale r B
    4*((r:ℚ)+1) ≤ t ∧ Schedule.Centered G (x,Newton.scale t p) := by
  let t₀ : ℚ := 1/(B:ℚ)
  let r := (rows G).length
  let a := Newton.Schedule.factor .grow r
  let i := Newton.Schedule.steps r (4*((r:ℚ)+1)/t₀)
  let s := (RoundedSchedule.startTarget G p B, Newton.scale t₀ p)
  have pos : 0 < t₀ := one_div_pos.mpr ((Newton.Schedule.budget_pos p).trans_le bound)
  have h := RoundedSchedule.run_centered G .grow s (RoundedSchedule.initialize_centered G p B bound) i
  have eq : (RoundedSchedule.run G a s i).2 = Newton.scale (finalScale r B) p :=
    (RoundedSchedule.run_objective G a s i).trans (Newton.Schedule.scale_scale _ _ _)
  refine ⟨(div_le_iff₀ pos).mp (Newton.Schedule.target_grow r _), ?_⟩
  change Schedule.Centered G ((RoundedSchedule.run G a s i).1, Newton.scale (finalScale r B) p)
  rw [←eq]
  exact h

private abbrev originalCertificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    BoundedMultipliers.Report G :=
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let x := RoundedSchedule.pricePoint G p B
  have inter : interior G x :=
    (last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))).2.1
  let t := finalScale (rows G).length B
  ⟨(readPrices x (fun r hr => (inter r hr).le)).witness hn hm c,
    weights G x (Newton.scale t p) t⟩

/-- Construct the label and the row masses from one metered, rounded Newton
run. The label charge includes the graph and objective setup, using the
allowance of BoundedQuery.readout_charge. -/
def measuredSolve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Work (BoundedMultipliers.Report G) :=
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let run := RoundedWork.pricePoint G p B
  have same := RoundedWork.pricePoint_value G p B (objective_budget c _ (BoundedQuery.le_upper c))
  have inter : interior G run.value := by
    rw [show run.value = _ from same]
    exact (last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))).2.1
  let scale := BoundedMultipliers.scaleWork (rows G).length B
  let z := BoundedMultipliers.weightsWork G run.value (Newton.scale scale.value p) scale.value
  ⟨⟨(readPrices run.value (fun r hr => (inter r hr).le)).witness hn hm c, z.value⟩,
    run.ops + 128*(QueryBudget.graphSize G)^2 + scale.ops + dim G + z.ops + 6⟩

private def measuredValue (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    BoundedMultipliers.Report G := (measuredSolve hn hm c).value

open private scaleWork_value weightsWork_value from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers

@[csimp] private theorem originalCertificate_eq_measured : @originalCertificate = @measuredValue := by
  funext n m G hn hm c
  simp only [originalCertificate, measuredValue, measuredSolve,
    RoundedWork.pricePoint_value _ _ _ (objective_budget c _ (BoundedQuery.le_upper c)),
    scaleWork_value, weightsWork_value]

/-- Both parts of the report come from the rounded endpoint of one call. -/
def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : BoundedMultipliers.Report G :=
  originalCertificate hn hm c

theorem measuredSolve_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (measuredSolve hn hm c).value = solve hn hm c := by
  change measuredValue hn hm c = originalCertificate hn hm c
  rw [originalCertificate_eq_measured]

/-- The rounded solver returns an optimal physical label. Its nonnegative
row masses meet the exact stationarity equations and certify a strict gap
below one half in doubled objective units. -/
theorem solve_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := solve hn hm c
    let w := fun j : RowIndex G => out.mass[j]
    out.label ∈ minimizers G c ∧
    (∀ j, 0 ≤ w j) ∧
    (∀ z, ∑ j, rowDot (row G j).terms z * w j = cost c z) ∧
    (bill c out.label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1/2 := by
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let x := RoundedSchedule.pricePoint G p B
  let r := (rows G).length
  let t := finalScale r B
  let q := Newton.scale t p
  have budget := objective_budget c _ (BoundedQuery.le_upper c)
  have ⟨large, inter, central⟩ := last_state G p B budget
  change 4*((r:ℚ)+1) ≤ t at large
  change interior G x at inter
  change energy G x (direction G x q).value ≤ 1/64 at central
  have pos : 0<t := by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have cert := gap_certificate G inter q (δ:=1/8) (by norm_num) (by norm_num)
    (by norm_num; exact central)
  have eqn (z) : pairing z q = t * (2*cost c z) := by
    change pairing z (Newton.scale t p) = _
    unfold pairing Newton.scale
    simp only [Vector.getElem_ofFn]
    rw [←pairing_cost]
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let w := fun j : RowIndex G => (solve hn hm c).mass[j]
  have weight (j : RowIndex G) : w j = multiplier G x q j / (2*t) :=
    weights_get x q t j
  have divide (f : RowIndex G → ℚ) :
      ∑ j, f j * w j = (∑ j, f j * multiplier G x q j)/(2*t) := by
    simp_rw [weight, ←mul_div_assoc]
    rw [Finset.sum_div]
  refine ⟨?_,?_,?_,?_⟩
  · apply read_minimizes hn hm c x (fun r hr => (inter r hr).le)
    intro y feasible
    have gap := (RoundedSchedule.pricePoint_gap G p B budget).2 y feasible
    change pairing x (objectiveVector G c) - pairing y (objectiveVector G c) < 1/2 at gap
    rw [pairing_cost,pairing_cost] at gap
    linarith
  · intro j
    change 0 ≤ w j
    rw [weight]
    exact div_nonneg (cert.1 _) (by positivity)
  · intro z
    change (∑ j, rowDot (row G j).terms z * w j) = _
    rw [divide,←stationarity G inter q z,eqn,div_eq_iff (by positivity)]
    ring
  · let prices := readPrices x (fun r hr => (inter r hr).le)
    have billBound := prices.bill_witness_le hn hm c
    change (bill c (solve hn hm c).label : ℝ) ≤
      2 * ∑ e, (length G x e : ℝ) * (c e : ℝ) at billBound
    have b : (bill c (solve hn hm c).label : ℚ) ≤ 2*cost c x := by
      unfold SparseValue.cost
      exact_mod_cast billBound
    have gap := cert.2.2
    rw [eqn] at gap
    change t*(2*cost c x) - dualValue G x q ≤ (1+1/8)*(r:ℚ) at gap
    change (bill c (solve hn hm c).label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1/2
    rw [divide]
    change _ < 2*(dualValue G x q/(2*t))+1/2
    have cancel : 2*(dualValue G x q/(2*t)) = dualValue G x q/t := by field_simp; ring
    rw [cancel,add_comm,←sub_lt_iff_lt_add',lt_div_iff₀ pos]
    nlinarith only [large,gap,mul_le_mul_of_nonneg_right b pos.le,Nat.cast_nonneg (α:=ℚ) r]

open Multiflow.AlgorithmArithmeticCG (Fits)
open private Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule.factor_magnitudes
  from Multiflow.Complexity.Rounding.DoubleCliqueScheduleBitSize
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.signedUnitFits
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.slackFits from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize

private theorem naturalFits (s : ℕ) : Fits s.size (s : ℚ) := by
  constructor
  · have b : (s : ℤ) ≤ (2:ℤ)^s.size := by exact_mod_cast (Nat.lt_size_self s).le
    simpa using b
  · change 1 ≤ 2^s.size
    exact Nat.pow_pos (by decide)

def scaleBits (G : Network n m) (B : ℕ) :=
  RoundedSchedule.phaseStepBound G B * (Newton.Schedule.block (rows G).length + 1).size + B.size

private theorem finalScale_fits (G : Network n m) (B : ℕ) :
    Fits (scaleBits G B) (finalScale (rows G).length B) := by
  let R := (rows G).length
  let f := Newton.Schedule.factor .grow R
  let P := (Newton.Schedule.block R + 1).size
  have fm := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule.factor_magnitudes .grow R
  have fFits : Fits P f := by
    constructor
    · rw [← Int.natCast_natAbs]
      exact_mod_cast fm.1.trans (Nat.lt_size_self _).le
    · exact fm.2.trans ((Nat.le_succ _).trans (Nat.lt_size_self _).le)
  have power (i : ℕ) : Fits (i*P) (f^i) := by
    induction i with
    | zero => norm_num [Fits]
    | succ i ih => simpa only [Nat.succ_mul,pow_succ] using Fits.product ih fFits
  have hot : RoundedSchedule.pricingSteps G B ≤ RoundedSchedule.phaseStepBound G B :=
    (Nat.le_add_left _ _).trans (RoundedSchedule.phase_steps_bound G B)
  change Fits _ (f^(RoundedSchedule.pricingSteps G B) * (1/(B:ℚ)))
  have t := Fits.product (power (RoundedSchedule.pricingSteps G B)) (Fits.inverse (naturalFits B))
  exact (by simpa only [one_div] using t :
      Fits (RoundedSchedule.pricingSteps G B*P+B.size) (f^(RoundedSchedule.pricingSteps G B)*(1/(B:ℚ)))).widen
    (Nat.add_le_add_right (Nat.mul_le_mul_right P hot) _)

private theorem objective_height (c : Fin G.nE → ℕ) (j : Fin (dim G)) :
    Schedule.coordinateBits (objectiveVector G c)[j.val] ≤ (2*BoundedQuery.upper c).size+1 := by
  obtain ⟨z,rfl⟩ := (index G).surjective j
  cases z with
  | inl e =>
    have h := Nat.size_le_size (Nat.mul_le_mul_left 2 (BoundedQuery.le_upper c e))
    have eqn : (2:ℚ)*(c e) = ((2*c e:ℕ):ℚ) := by push_cast; rfl
    simp only [objectiveVector,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
    rw [eqn]
    simp only [Schedule.coordinateBits,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,Nat.size_one]
    exact max_le (h.trans (Nat.le_succ _)) (by omega)
  | inr v => simp [objectiveVector,Schedule.coordinateBits]

/-- Height for the two actual vectors at the final readout. Its dependence on
the numerical capacity bound and the scalar initialization is logarithmic. -/
def readInputBits (G : Network n m) (B L : ℕ) :=
  (dim G).size + RoundedSchedule.callPositionBits G B L + scaleBits G B + L + 1

private theorem readInputFits (c : Fin G.nE → ℕ) :
    let p := objectiveVector G c
    let B := BoundedQuery.ratio G (BoundedQuery.upper c)
    let L := (2*BoundedQuery.upper c).size+1
    let x := RoundedSchedule.pricePoint G p B
    let t := finalScale (rows G).length B
    let H := readInputBits G B L
    dim G ≤ 2^H ∧ (∀ j : Fin (dim G), Fits H x[j.val]) ∧
      (∀ j : Fin (dim G), Fits H (Newton.scale t p)[j.val]) := by
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let L := (2*BoundedQuery.upper c).size+1
  let p := objectiveVector G c
  have b := objective_budget c _ (BoundedQuery.le_upper c)
  have all := (RoundedSchedule.pricePoint_all_position_bits G p B L b (objective_height c)).2
  refine ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
    (show (dim G).size ≤ readInputBits G B L by unfold readInputBits; omega)),?_,?_⟩
  · intro j
    have z := all (RoundedSchedule.pricingSteps G B) le_rfl j
    exact (Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)).widen
      (show RoundedSchedule.callPositionBits G B L ≤ readInputBits G B L by unfold readInputBits; omega)
  · intro j
    have z := objective_height c j
    have pb := Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)
    simpa only [Newton.scale,Vector.getElem_ofFn] using
      (Fits.product (finalScale_fits G B) pb).widen
        (show scaleBits G B + L ≤ readInputBits G B L by unfold readInputBits; omega)

/-- Bound for the reduced rational values at and within the final mass readout
in terms of the original graph and the binary capacity width. -/
def massBits (G : Network n m) (B L : ℕ) :=
  let H := readInputBits G B L
  let K := cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length H)
  3*(K+1) + 2*(3*(H+1)+6) + scaleBits G B + 2

/-- Each rational actually stored in the report has bounded reduced numerator
and denominator, including the division by the final barrier scale. -/
theorem mass_fits (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (j : RowIndex G) :
    Fits (massBits G (BoundedQuery.ratio G (BoundedQuery.upper c))
      ((2*BoundedQuery.upper c).size+1)) (solve hn hm c).mass[j] := by
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let L := (2*BoundedQuery.upper c).size+1
  let H := readInputBits G B L
  let K := cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length H)
  let x := RoundedSchedule.pricePoint G p B
  let t := finalScale (rows G).length B
  let q := Newton.scale t p
  let r := row G j
  obtain ⟨hdim, hx, hq⟩ := readInputFits c
  have inside : interior G x := (last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))).2.1
  have dir (i : Fin (dim G)) : Fits K (direction G x q).value[i.val] := by
    have b := direction_bit_size_of_input G x q inside H hdim hx hq i
    exact Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes b.1 b.2
  have mem : r ∈ rows G := List.getElem_mem j.isLt
  have width := row_width G r mem
  have sb := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.slackFits G x H hx r mem
  have dots : Fits (3*(K+1)) (rowDot r.terms (direction G x q).value) := by
    have b := Fits.listSum r.terms (fun e => scalar e.2 * (direction G x q).value[e.1.val]) K (by
      intro e _
      simpa using Fits.product (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.signedUnitFits e.2) (dir e.1))
    exact b.widen (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (K+1) width)
  have b1 : Fits 0 (1:ℚ) := by norm_num [Fits]
  have b2 : Fits 1 (2:ℚ) := by norm_num [Fits]
  have mass := Fits.quotient
    (Fits.quotient (Fits.addends b1 (Fits.opposite (Fits.quotient dots sb))) sb)
    (Fits.product b2 (finalScale_fits G B))
  change Fits _ (weights G x q t)[j]
  rw [weights_get]
  simpa only [multiplier,relative,sub_eq_add_neg, t,r] using
    (mass.widen (show _ ≤ massBits G B L by dsimp [massBits,H,K]; omega))

end Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate
