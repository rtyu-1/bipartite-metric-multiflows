import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedGridReply
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace

/-! The original-capacity search constructs smaller integer queries before it
calls the rounded pricing solver. All of these calls share one precision
bound computed from the graph, including the last call on the retained rays. -/

namespace Multiflow.DoubleClique.ProjectionQueryBits

open OptimizedPricing SparseNewton SparseNewton.Barrier RoundedSchedule
open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open CapacityRays RawPriceProgress RawPriceLoop
open private Multiflow.DoubleClique.RawPriceLoop.aggregate_size
  Multiflow.DoubleClique.RawPriceLoop.step Multiflow.DoubleClique.RawPriceLoop.ask
  from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
open private Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.objective_height
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private Multiflow.DoubleClique.OptimizedPricing.BoundedQuery.objective_budget
  from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule.fits_of_bits
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace

variable {n m : ℕ} {G : Network n m}

def queryOf (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G)) (dir : Direction G c rs) :
    Fin G.nE → ℕ :=
  match dir with
  | .zero _ _ _ => aggregate rs
  | .move old _ u _ _ _ _ _ _ => fun e => (query old u H e).1

def queryAt (c : Fin G.nE → ℕ) (rs : List (Ray G)) : Fin G.nE → ℕ :=
  queryOf c (PhysicalPricing.allowance G) rs (RawPriceProjection.direction c rs)

private theorem legal_of (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G))
    (len : rs.length ≤ G.nE) (dir : Direction G c rs) :
    ∀ e, queryOf c H rs dir e ≤ limit G.nE H := by
  intro e
  cases dir with
  | zero old same decomp =>
    have le := (Multiflow.DoubleClique.RawPriceLoop.aggregate_size rs e).trans (Nat.mul_le_mul_left 2 len)
    simp only [queryOf, limit]
    omega
  | move old same u a pos decomp orth unit norm =>
    have cap : old.length ≤ G.nE := by simpa [←same] using len
    have le := (query_spec c old u H a pos decomp unit e).2.1
    have mul := Nat.mul_le_mul_left (penalty G.nE H) (Nat.mul_le_mul_left 2 cap)
    simp only [queryOf, limit]
    omega

theorem queryAt_legal (c : Fin G.nE → ℕ) (rs : List (Ray G)) (len : rs.length ≤ G.nE) :
    ∀ e, queryAt c rs e ≤ limit G.nE (PhysicalPricing.allowance G) :=
  legal_of c _ rs len _

private theorem ask_congr {H : ℕ} (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ limit G.nE H) (f g : Oracle G H)
    (atB : ∀ h, f b h = g b h) :
    Multiflow.DoubleClique.RawPriceLoop.ask f b legal = Multiflow.DoubleClique.RawPriceLoop.ask g b legal := by
  have transport (v : Fin G.nE → ℕ) (eq : v = b) (h : ∀ e, v e ≤ limit G.nE H) :
      (eq ▸ f v h : Reply G b H) = (eq ▸ g v h) := by
    subst v
    exact atB _
  exact transport _ _ _
  
private theorem false_left {α : Sort _} (h : False) (a : α) : h.elim = a := h.elim

/-- The release step only observes the oracle at this exact capacity vector.
This covers both the search branch and the terminating branch. -/
theorem step_oracle_congr (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G))
    (keep : Kept c rs) (len : rs.length ≤ G.nE) (dir : Direction G c rs)
    (f g : Oracle G H) (atB : ∀ h, f (queryOf c H rs dir) h = g (queryOf c H rs dir) h) :
    Multiflow.DoubleClique.RawPriceLoop.step c H rs keep len dir f =
    Multiflow.DoubleClique.RawPriceLoop.step c H rs keep len dir g := by
  cases dir with
  | zero old eq dec =>
    simp only [queryOf] at atB
    simp only [Multiflow.DoubleClique.RawPriceLoop.step, ask_congr _ _ f g atB]
  | move old eq u a pos dec orth unit norm =>
    simp only [queryOf] at atB
    let D := Direction.move old eq u a pos dec orth unit norm
    have agree := ask_congr _ (legal_of c H rs len D) f g atB
    dsimp only [D,queryOf] at agree
    simp only [Multiflow.DoubleClique.RawPriceLoop.step]
    split <;> rename_i hf <;> split <;> rename_i hg
    all_goals rw [agree] at hf
    all_goals first | apply false_left | (symm; apply false_left) | (cases Option.some.inj (hf.symm.trans hg); rfl)

/-- One upper bound for the maxima of all capacity tables supplied to the
rounded solver. It does not contain any of the original capacity values. -/
def cap (G : Network n m) := 2^9*(QueryBudget.graphSize G)^5

theorem upper_le (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ limit G.nE (PhysicalPricing.allowance G)) :
    BoundedQuery.upper b + 1 ≤ cap G :=
  OriginalQueryBudget.limit_polynomial G (OriginalQueryBudget.rowBudget_le G) (BoundedQuery.upper_le b _ legal)

theorem capacity_bits (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ limit G.nE (PhysicalPricing.allowance G)) :
    (BoundedQuery.upper b).size ≤ 9+5*(QueryBudget.graphSize G).size := by
  let D := QueryBudget.graphSize G
  have h : D^5 ≤ (2^D.size)^5 := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  apply Nat.size_le.mpr
  have strict : BoundedQuery.upper b < 2^9*D^5 := upper_le b legal
  exact strict.trans_le ((Nat.mul_le_mul_left (2^9) h).trans_eq (by rw [pow_add, Nat.mul_comm 5, pow_mul]))

def ratioBound (G : Network n m) := BoundedQuery.ratio G (cap G)
def objectiveBits (G : Network n m) := (2*cap G).size+1
def massBits (G : Network n m) := RoundedPriceCertificate.massBits G (ratioBound G) (objectiveBits G)
def arcBits (G : Network n m) := (massBits G+1)*(rows G).length

private theorem position_mono {a b p q : ℕ} (ab : a ≤ b) (pq : p ≤ q) :
    callPositionBits G a p ≤ callPositionBits G b q := by
  simp only [callPositionBits, phaseStepBound]
  gcongr <;> exact Nat.size_le_size ab

private theorem mass_mono {a b p q : ℕ} (ab : a ≤ b) (pq : p ≤ q) :
    RoundedPriceCertificate.massBits G a p ≤ RoundedPriceCertificate.massBits G b q := by
  unfold RoundedPriceCertificate.massBits RoundedPriceCertificate.readInputBits
    RoundedPriceCertificate.scaleBits cgCoordinateBits systemBits
  dsimp only
  have pos := position_mono (G:=G) ab pq
  have steps : phaseStepBound G a ≤ phaseStepBound G b := by
    simp only [phaseStepBound]
    gcongr
    exact Nat.size_le_size ab
  gcongr <;> exact Nat.size_le_size ab

private theorem ratio_le (b : Fin G.nE → ℕ) (h : BoundedQuery.upper b ≤ cap G) :
    BoundedQuery.ratio G (BoundedQuery.upper b) ≤ ratioBound G := by
  unfold ratioBound BoundedQuery.ratio
  gcongr

private theorem objective_le (b : Fin G.nE → ℕ) (h : BoundedQuery.upper b ≤ cap G) :
    (2*BoundedQuery.upper b).size+1 ≤ objectiveBits G :=
  Nat.add_le_add_right (Nat.size_le_size (Nat.mul_le_mul_left _ h)) _


open private Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers.finalScale
  from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
open private Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.readInputFits
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate

private abbrev pvec (b : Fin G.nE → ℕ) := SparseValue.objectiveVector G b
private abbrev budget (b : Fin G.nE → ℕ) := BoundedQuery.ratio G (BoundedQuery.upper b)
private abbrev coolingStart (G : Network n m) : Newton.Schedule.State (dim G) :=
  (start G, (seed G).value)
private abbrev pricingStart (b : Fin G.nE → ℕ) : Newton.Schedule.State (dim G) :=
  (startTarget G (pvec b) (budget b), Newton.scale (1 / (budget b : ℚ)) (pvec b))

private abbrev stateAt (G : Network n m) (ph : Newton.Schedule.Phase)
    (s : Newton.Schedule.State (dim G)) (i : ℕ) :=
  run G (Newton.Schedule.factor ph (rows G).length) s i

/-- Inputs of the Newton directions executed for this query, including the
change of objective and the direction used to read stationary multipliers. -/
inductive NewtonCall (b : Fin G.nE → ℕ) : Vec (dim G) → Vec (dim G) → Prop where
  | cooling (i : ℕ) (hi : i+1 ≤ coolingSteps G) :
      NewtonCall b (stateAt G .decay (coolingStart G) i).1
        (Newton.scale (Newton.Schedule.factor .decay (rows G).length) (stateAt G .decay (coolingStart G) i).2)
  | change : NewtonCall b (cold G).1 (pricingStart b).2
  | pricing (i : ℕ) (hi : i+1 ≤ pricingSteps G (budget b)) :
      NewtonCall b (stateAt G .grow (pricingStart b) i).1
        (Newton.scale (Newton.Schedule.factor .grow (rows G).length) (stateAt G .grow (pricingStart b) i).2)
  | readout : NewtonCall b (pricePoint G (pvec b) (budget b))
      (Newton.scale (Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers.finalScale
        (rows G).length (budget b)) (pvec b))

def newtonBits (G : Network n m) :=
  RoundedPriceCertificate.readInputBits G (ratioBound G) (objectiveBits G)

private theorem read_mono {a b p q : ℕ} (ab : a ≤ b) (pq : p ≤ q) :
    RoundedPriceCertificate.readInputBits G a p ≤ RoundedPriceCertificate.readInputBits G b q := by
  have pos := position_mono (G:=G) ab pq
  simp only [RoundedPriceCertificate.readInputBits, RoundedPriceCertificate.scaleBits,phaseStepBound]
  gcongr <;> exact Nat.size_le_size ab

structure NewtonInput (G : Network n m) (x q : Vec (dim G)) : Prop where
  inside : interior G x
  dimension : dim G ≤ 2^(newtonBits G)
  position : ∀ j : Fin (dim G), Fits (newtonBits G) x[j.val]
  objective : ∀ j : Fin (dim G), Fits (newtonBits G) q[j.val]

private theorem dim_fits (G : Network n m) : dim G ≤ 2^(newtonBits G) :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by
    dsimp only [newtonBits, RoundedPriceCertificate.readInputBits]; omega))

private theorem input_of_sizes (G : Network n m) {W : ℕ} (Wle : W ≤ newtonBits G) (x q : Vec (dim G)) (inside : interior G x)
      (wx : ∀ j : Fin (dim G), Schedule.coordinateBits x[j.val] ≤ W)
      (wq : ∀ j : Fin (dim G), Schedule.coordinateBits q[j.val] ≤ W) : NewtonInput G x q := by
    have vec (v : Vec (dim G)) (h : ∀ j : Fin (dim G), Schedule.coordinateBits v[j.val] ≤ W)
        (i : Fin (dim G)) : Fits (newtonBits G) v[i.val] :=
      Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedSchedule.fits_of_bits
        ((le_max_left ..).trans ((h i).trans Wle)) ((le_max_right ..).trans ((h i).trans Wle))
    exact ⟨inside,dim_fits G,vec x wx,vec q wq⟩

private theorem position_le_read (G : Network n m) (B L : ℕ) :
    callPositionBits G B L ≤ RoundedPriceCertificate.readInputBits G B L := by
  dsimp only [RoundedPriceCertificate.readInputBits]
  omega

theorem newton_input (b : Fin G.nE → ℕ) (ub : BoundedQuery.upper b ≤ cap G)
    {x q : Vec (dim G)} (called : NewtonCall b x q) : NewtonInput G x q := by
  let L := (2*BoundedQuery.upper b).size+1
  let W := callPositionBits G (budget b) L
  have B := Multiflow.DoubleClique.OptimizedPricing.BoundedQuery.objective_budget b _ (BoundedQuery.le_upper b)
  have heights := Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.objective_height b
  have cw := pricePoint_all_position_bits G (pvec b) (budget b) L B heights
  have qw := pricePoint_all_objective_bits G (pvec b) (budget b) L B heights
  have read := read_mono (G:=G) (ratio_le b ub) (objective_le b ub)
  have Wle : W ≤ newtonBits G := (position_le_read G (budget b) L).trans read
  have dimBound := dim_fits G
  cases called with
  | cooling i hi =>
    have centered : Schedule.Centered G (coolingStart G) :=
      ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩
    exact input_of_sizes G Wle _ _ (run_centered G .decay _ centered i).1 (cw.1 i (Nat.le_of_succ_le hi)) (qw.1 (i+1) hi)
  | change =>
    exact input_of_sizes G Wle _ _ (cold_spec G).1.1 (cw.1 _ le_rfl) (qw.2 0 (Nat.zero_le _))
  | pricing i hi =>
    exact input_of_sizes G Wle _ _ (run_centered G .grow _ (initialize_centered G (pvec b) (budget b) B) i).1
      (cw.2 i (Nat.le_of_succ_le hi)) (qw.2 (i+1) hi)
  | readout =>
    obtain ⟨_,hx,hq⟩ := Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.readInputFits b
    exact ⟨(RoundedPriceCertificate.last_state G (pvec b) (budget b) B).2.1,dimBound,
      fun i => (hx i).widen read,fun i => (hq i).widen read⟩

theorem NewtonInput.cg_trace {x q : Vec (dim G)} (h : NewtonInput G x q) :
    CGTraceAt G x q (newtonBits G) := fun k hk =>
  pricing_cg_step_bits G x q _ k h.inside h.dimension h.position h.objective hk

open SparseNewton.RowDual
open GeneratorAssembly

/-- Quantities supplied to and returned by the rounded pricing oracle at an
arbitrary reachable call. Every right-hand side depends only on the graph. -/
structure ReplyBits (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : Prop where
  capacity : (BoundedQuery.upper b).size ≤ 9+5*(QueryBudget.graphSize G).size
  newton : ∀ {x q}, NewtonCall b x q → NewtonInput G x q
  mass : ∀ j : RowIndex G, Fits (massBits G) (RoundedPriceCertificate.solve hn hm b).mass[j]
  arc : ∀ (i : Coordinate n m) (e : Fin G.nE), Fits (arcBits G)
    (netTable G (RoundedGridReply.weights hn hm b)).value[(number i).val][e.val]
  integer : ∀ (i : Coordinate n m) (e : Fin G.nE),
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    let t := GridPricing.integerTable G K U (netTable G (RoundedGridReply.weights hn hm b)).value
    (t[number i][e]).1.natAbs.size ≤ K.size+(cap G).size
  paths : ∀ r : Route G × ℕ, r ∈ (RoundedGridReply.reply hn hm b).paths →
    let K := GridArcs.denominator G
    r.2.size ≤ K.size+(cap G).size ∧
      ((r.2:ℚ)/K).num.natAbs.size ≤ K.size+(cap G).size ∧
      ((r.2:ℚ)/K).den.size ≤ K.size

theorem of_legal (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ limit G.nE (PhysicalPricing.allowance G)) : ReplyBits hn hm b := by
  have top := upper_le b legal
  have ub : BoundedQuery.upper b ≤ cap G := by omega
  have masses := mass_mono (G:=G) (ratio_le b ub) (objective_le b ub)
  refine ⟨capacity_bits b legal,fun h => newton_input b ub h,
    fun j => (RoundedPriceCertificate.mass_fits hn hm b j).widen masses, ?_, ?_, ?_⟩
  · intro i e
    exact (RoundedGridReply.stored_arc_fits hn hm b i e).widen
      (Nat.mul_le_mul_right (rows G).length (Nat.add_le_add_right masses 1))
  · intro i e
    exact (RoundedGridReply.quantized_arc_bits hn hm b i e).trans
      (Nat.add_le_add_left (Nat.size_le_size top) _)
  · intro r mem
    obtain ⟨e,_,cnt,num,den⟩ := RoundedGridReply.path_weight_bits hn hm b mem
    have size := Nat.add_le_add_left (Nat.size_le_size ((BoundedQuery.le_upper b e).trans ub))
      (GridArcs.denominator G).size
    exact ⟨cnt.trans size,num.trans size,den⟩

/-- Apply at any ray list visited by the original capacity driver. The
bound covers its concrete projection, also when it gives the zero direction. -/
theorem at_projected_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (rs : List (Ray G)) (len : rs.length ≤ G.nE) : ReplyBits hn hm (queryAt c rs) :=
  of_legal hn hm _ (queryAt_legal c rs len)


open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate from Multiflow.Optimization.Rounding.DoubleCliqueRowArcs
open private Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply.nat_fits
  Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply.floor_trace from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedGridReply

/-- A common height for the initial dot product which starts each CG solve. -/
theorem NewtonInput.initial_dot {x q : Vec (dim G)} (h : NewtonInput G x q) :
    let rhs := (Newton.rhs (cgRows G x) q).value
    let L := systemBits (rows G).length (newtonBits G)
    Multiflow.AlgorithmArithmeticCG.TraceBits.DotTrace rhs rhs ((3*L+1)*(dim G+1)) :=
  pricing_cg_initial_dot G x q _ h.dimension h.position h.objective

/-- The physical Hessian product inside the CG call, including partial row
reads, partial updates and the divide by the squared slack. -/
theorem NewtonInput.hessian_bits {x q : Vec (dim G)} (h : NewtonInput G x q)
    (i : ℕ) (hi : i ≤ dim G) (r : Constraint (dim G)) (hr : r ∈ rows G)
    (u t : ℕ) (j : Fin (dim G)) :
    let L := newtonBits G
    let rs := cgRows G x
    let op := Newton.realize rs
    let v := (Multiflow.AlgorithmArithmeticCG.TraceBits.run op (Newton.rhs rs q).value i).p
    let S := Multiflow.AlgorithmArithmeticCG.TraceBits.searchBits (dim G) (dim G) (systemBits (rows G).length L)
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let y := (Newton.realize ((prepare x (rows G)).value.take u) v).value
    let B := ((rows G).length+1)*(4+3*(S+1)+2*(3*(L+1)+6))+1
    Fits B (gather v (r.terms.take t) 0).value ∧ Fits B sq ∧ Fits B w ∧
      Fits B y[j.val] ∧ Fits B (scatter w (r.terms.take t) y).value[j.val] :=
  pricing_cg_hessian_bits G x q _ i h.inside h.dimension h.position h.objective hi r hr u t j

/-- The physical table after any number of row deposits at any projected query. -/
theorem projected_arc_prefix (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (rs : List (Ray G)) (len : rs.length ≤ G.nE) (t : ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    let b := queryAt c rs
    let w := RoundedGridReply.weights hn hm b
    let xs := (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames G w).take t
    let tab := Vector.replicate (k n m) (Vector.replicate G.nE (0:ℚ))
    Fits (arcBits G) (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate
      G xs tab).value[(number i).val][e.val] := by
  let b := queryAt c rs
  have ub := (Nat.le_succ _).trans (upper_le b (queryAt_legal c rs len))
  have masses := mass_mono (G:=G) (ratio_le b ub) (objective_le b ub)
  exact (RoundedGridReply.arc_prefix_fits hn hm b t i e).widen
    (Nat.mul_le_mul_right (rows G).length (Nat.add_le_add_right masses 1))

def quantizationBits (G : Network n m) :=
  let K := GridArcs.denominator G
  let depth := (K*cap G).log2+1
  K.size + arcBits G + depth*(depth+1)

/-- Every rational argument in the actual recursive grid search, uniformly
over all outer calls and all original capacities. -/
theorem projected_quantization_trace (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (rs : List (Ray G)) (len : rs.length ≤ G.nE) (i : Coordinate n m) (e : Fin G.nE) :
    let b := queryAt c rs
    let K := GridArcs.denominator G
    let d := (K*(BoundedQuery.upper b+1)).log2+1
    let x := (netTable G (RoundedGridReply.weights hn hm b)).value[(number i).val][e.val]
    if x < 0 then RoundedGridReply.FloorTrace (quantizationBits G) d ((K:ℚ)*(-x))
    else RoundedGridReply.FloorTrace (quantizationBits G) d ((K:ℚ)*x) := by
  let b := queryAt c rs
  let K := GridArcs.denominator G
  have xfit := (at_projected_query hn hm c rs len).arc i e
  have kfit := Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply.nat_fits K K.size
    (Nat.lt_size_self K).le
  have d : (K*(BoundedQuery.upper b+1)).log2+1 ≤ (K*cap G).log2+1 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ (upper_le b (queryAt_legal c rs len)))) _
  have width : K.size + arcBits G + ((K*(BoundedQuery.upper b+1)).log2+1)*
      ((K*(BoundedQuery.upper b+1)).log2+1+1) ≤ quantizationBits G :=
    Nat.add_le_add_left (Nat.mul_le_mul d (Nat.add_le_add_right d 1)) _
  dsimp only
  split
  · exact Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply.floor_trace _
      (Fits.product kfit (Fits.opposite xfit)) width
  · exact Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply.floor_trace _
      (Fits.product kfit xfit) width

end Multiflow.DoubleClique.ProjectionQueryBits
