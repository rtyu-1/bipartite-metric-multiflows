import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits

/-! A moving price projection compares the amount left on each edge after a
grid reply. Before that comparison the solver has already built the scale
for the final dual multipliers. We bound the operands of both calculations
at every call of the original and doubled projection loops. -/
namespace Multiflow.DoubleClique.ProjectionIntermediateReads

open CapacityRays RawPriceLoop RawPriceProgress OptimizedPricing SparseNewton
open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmeticSparse
open Barrier.RoundedSchedule ProjectionSearchBits ProjectionQueryBits InputPolynomial
open private ProjectionInputBits.Site ProjectionInputBits.Site.mk ProjectionInputBits.prec
  ProjectionInputBits.width ProjectionInputBits.height ProjectionInputBits.width_polynomial
  ProjectionInputBits.oracleWidth from Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
open private ProjectionQueryBits.mass_mono ProjectionQueryBits.ratio_le
  ProjectionQueryBits.objective_le from Multiflow.Complexity.Pricing.DoubleCliqueProjectionQueryBits
open private Barrier.Schedule.factor_magnitudes from Multiflow.Complexity.Rounding.DoubleCliqueScheduleBitSize
open private RoundedPriceCertificate.finalScale_fits RoundedPriceCertificate.naturalFits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private BoundedMultipliers.finalScale BoundedMultipliers.powerLoop from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
open private rootFrom_spec logCost_value hot_ratio step_nat from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ} {G : Network n m}

/-- Intermediate reduced fractions of the subtraction and divisions in
the edge slack used by the moving branch. -/
def Slack (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let p := RoundedGridReply.reply hn hm b
  ∀ e, let load := (RawPaths.loadUnits p.paths e : ℚ)/p.den
       numdenWidth load ≤ W ∧ numdenWidth ((b e:ℚ)-load) ≤ W ∧
       numdenWidth (slackAmount b p.den p.paths e) ≤ W

/-- Observe every accumulator of the tail-recursive multiplier in the
metered certificate, including its initial reciprocal and final write. -/
def scaleTrace (f : ℚ) : ℕ → ℚ → ℚ × List ℚ
  | 0, t => (t,[t])
  | k+1, t =>
    let rest := scaleTrace f k (f*t)
    (rest.1,t :: rest.2)

private theorem scaleTrace_value (f : ℚ) (k : ℕ) (t : ℚ) :
    (scaleTrace f k t).1 = BoundedMultipliers.powerLoop f k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (f*t)

private theorem scaleTrace_register (f : ℚ) (k : ℕ) (t : ℚ) {v : ℚ}
    (mem : v ∈ (scaleTrace f k t).2) : ∃ i≤k, v = f^i*t := by
  induction k generalizing t with
  | zero =>
    have eq : v=t := by simpa [scaleTrace] using mem
    exact ⟨0,le_rfl,by simpa using eq⟩
  | succ k ih =>
    rcases List.mem_cons.mp mem with rfl | next
    · exact ⟨0,Nat.zero_le _,by simp⟩
    · obtain ⟨i, le, eq⟩ := ih (f*t) next
      exact ⟨i+1,Nat.succ_le_succ le,by rw [eq,pow_succ,mul_assoc]⟩

/-- After the two bounded integer subroutines initialize the step count
and factor, the executable uses exactly the recurrence followed here. -/
theorem measured_scale_trace (G : Network n m) (B : ℕ) :
    let R := (rows G).length
    (scaleTrace (Newton.Schedule.factor .grow R) (pricingSteps G B) (1/(B:ℚ))).1 =
      (BoundedMultipliers.scaleWork R B).value := by
  dsimp only
  rw [scaleTrace_value,BoundedMultipliers.scaleWork]
  simp only [(rootFrom_spec _ _).1,min_eq_left (Nat.sqrt_le_self _),logCost_value,
    pricingSteps,hot_ratio,step_nat]
  rfl

/-- The power in finalScale raises numerator and denominator separately.
Any two prefix powers whose exponents fit may be multiplied, in particular
two equal powers in a squaring step. -/
def Powers (G : Network n m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let R := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper b)
  let k := pricingSteps G B
  let f := Newton.Schedule.factor .grow R
  (∀ i, i≤k → numdenWidth (f^i)≤W ∧
    (f.num^i).natAbs.size≤W ∧ (f.den^i).size≤W) ∧
  (∀ i j, i+j≤k → numdenWidth (f^i*f^j)≤W ∧
    (f.num^i*f.num^j).natAbs.size≤W ∧ (f.den^i*f.den^j).size≤W) ∧
  numdenWidth (f^k*(1/(B:ℚ)))≤W ∧
  f^k*(1/(B:ℚ)) = BoundedMultipliers.finalScale R B ∧
  let trace := scaleTrace f k (1/(B:ℚ))
  trace.1 = (BoundedMultipliers.scaleWork R B).value ∧
    ∀ v ∈ trace.2, numdenWidth v ≤ W

def moving {c : Fin G.nE → ℕ} {rs : List (Ray G)} : Direction G c rs → Prop
  | .zero .. => False
  | .move .. => True

def FromOriginal (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ a ∈ sites hn hm t, let b := queryAt t a.rays
      Powers G b W ∧ (moving (RawPriceProjection.direction t a.rays) → Slack hn hm b W)

private theorem powers (b : Fin G.nE → ℕ) {W : ℕ}
    (room : RoundedPriceCertificate.scaleBits G (BoundedQuery.ratio G (BoundedQuery.upper b))+1≤W) :
    Powers G b W := by
  let R := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper b)
  let k := pricingSteps G B
  let f := Newton.Schedule.factor .grow R
  let P := (Newton.Schedule.block R+1).size
  have fm := Barrier.Schedule.factor_magnitudes .grow R
  have factor : Fits P f := by
    constructor
    · rw [←Int.natCast_natAbs]
      exact_mod_cast fm.1.trans (Nat.lt_size_self _).le
    · exact fm.2.trans ((Nat.le_succ _).trans (Nat.lt_size_self _).le)
  have available : k≤phaseStepBound G B :=
    (Nat.le_add_left _ _).trans (phase_steps_bound G B)
  have pw (i : ℕ) : Fits (i*P) (f^i) := by
    induction i with
    | zero => norm_num [Fits]
    | succ i ih => simpa only [Nat.succ_mul,pow_succ] using Fits.product ih factor
  have bound (i) (hi : i≤k) : numdenWidth (f^i)≤W := by
    apply (fits_length (pw i)).trans
    have h := Nat.mul_le_mul_right P (hi.trans available)
    change phaseStepBound G B*P+B.size+1≤W at room
    omega
  refine ⟨?_,?_,?_,rfl,measured_scale_trace G B,?_⟩
  · intro i hi
    have h := bound i hi
    exact ⟨h,by simpa only [Rat.num_pow] using ((le_max_left ..).trans h : (f^i).num.natAbs.size≤W),
      by simpa only [Rat.den_pow] using ((le_max_right ..).trans h : (f^i).den.size≤W)⟩
  · intro i j le
    have h := bound (i+j) le
    refine ⟨by simpa only [pow_add] using h,?_,?_⟩
    · have n := (le_max_left ..).trans h
      change (f^(i+j)).num.natAbs.size≤W at n
      rw [Rat.num_pow,pow_add] at n
      exact n
    · have d := (le_max_right ..).trans h
      change (f^(i+j)).den.size≤W at d
      rw [Rat.den_pow,pow_add] at d
      exact d
  · exact (fits_length (RoundedPriceCertificate.finalScale_fits G B)).trans room
  · intro v mem
    obtain ⟨i,hi,rfl⟩ := scaleTrace_register f k (1/(B:ℚ)) mem
    have seed : Fits B.size (1/(B:ℚ)) := by
      simpa only [one_div] using Fits.inverse (RoundedPriceCertificate.naturalFits B)
    have used := Nat.mul_le_mul_right P (hi.trans available)
    apply (fits_length (Fits.product (pw i) seed)).trans
    change phaseStepBound G B*P+B.size+1≤W at room
    omega

private theorem for_round (hn : 0<n) (hm : 0<m) (t : Fin G.nE → ℕ) (a : ProjectionExecution.Visit G)
    (L W : ℕ) (room : ProjectionInputBits.width G L a.rays.length+1≤W) :
    let b := queryAt t a.rays
    Powers G b W ∧ (moving (RawPriceProjection.direction t a.rays) → Slack hn hm b W) := by
  let b := queryAt t a.rays
  let p := RoundedGridReply.reply hn hm b
  let K := GridArcs.denominator G
  let D := K.size
  let B := (cap G).size
  have legal := queryAt_legal t a.rays a.dimension
  have upper : BoundedQuery.upper b≤cap G := (Nat.le_succ _).trans (upper_le b legal)
  have caps (e) : b e ≤ 2^B :=
    (BoundedQuery.le_upper b e).trans (upper.trans (Nat.lt_size_self _).le)
  have den : p.den=K := (RoundedGridReply.reply_spec hn hm b).2.1
  have capDen : p.den≤2^D := den ▸ (Nat.lt_size_self _).le
  have pos : 0<p.den := den ▸ GridArcs.denominator_pos G
  have mass := ProjectionQueryBits.mass_mono (G:=G) (ProjectionQueryBits.ratio_le b upper)
    (ProjectionQueryBits.objective_le b upper)
  have outer : ProjectionInputBits.oracleWidth G≤W := by dsimp only [ProjectionInputBits.width] at room; omega
  have rhs : B+(D+B+D)+2+1≤W := by
    dsimp only [ProjectionInputBits.width] at room
    dsimp only [B,D,K]; omega
  refine ⟨powers b ?_,fun _ e => ?_⟩
  · have massRoom : ProjectionQueryBits.massBits G≤W := by
      dsimp only [ProjectionInputBits.oracleWidth] at outer; omega
    have mb := mass.trans massRoom
    dsimp only [RoundedPriceCertificate.massBits] at mb
    omega
  · have vals := (RawProjectionBits.choose_amounts_fits pos capDen caps p.valid).1 e
    have div2 : Fits (B+(D+B+D)+1+1) (slackAmount b p.den p.paths e) := by
      exact Fits.quotient vals.2 (show Fits 1 (2:ℚ) by norm_num [Fits])
    exact ⟨(fits_length vals.1).trans (by omega),(fits_length vals.2).trans (by omega),
      (fits_length div2).trans (by omega)⟩

/-- One polynomial in the input before doubling bounds both original price
searches, even when the retained rays and resulting queries differ. -/
theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      FromOriginal hn hm G c (A*(input G c)^k) := by
  obtain ⟨A,k,bound⟩ := ProjectionInputBits.width_polynomial
  refine ⟨A+1,k,?_⟩
  intro n m hn hm G c t ht a visit
  let S := input G c
  have pos : 0<S := by unfold S input; omega
  have one : 1≤S^k := one_le_pow₀ pos
  have h := bound (ProjectionInputBits.Site.mk n m G c a.rays.length a.dimension)
  change ProjectionInputBits.width G (ProjectionInputBits.prec c) a.rays.length≤A*S^k at h
  apply for_round hn hm t a (ProjectionInputBits.prec c)
  change _≤(A+1)*S^k
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Multiflow.DoubleClique.ProjectionIntermediateReads

