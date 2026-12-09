import Multiflow.Complexity.Rounding.DoubleCliqueMultiplierExecutionWrites
import Multiflow.Complexity.Rounding.DoubleCliqueMultiplierScaleExecution
import Multiflow.Complexity.Registers.DoubleCliqueArcDepositExecution
import Multiflow.Complexity.Registers.DoubleCliqueGridQuantizationExecution
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleVisits

/-! The opening search issues a sequence of bounded queries. For each query,
record the two-phase price computation, scale reconstruction, the objective passed to the last
direction solve, construction of the row multipliers, accumulation of the signed
arc table and quantization of every cell. Repeated queries
are recorded with their multiplicities, including the terminating query. -/
namespace Multiflow.DoubleClique.OriginalSearchWrites

open AlgorithmArithmeticSparse OptimizedPricing SparseNewton Barrier RowDual RecursiveRoundedPriceBits
open ProjectionQueryBits
open private BoundedMultipliers.finalScale BoundedMultipliers.scaleWork_value
  from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ} {G : Network n m}

/-- Query inputs in the order in which the measured projection tests them. -/
def queries (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : List (Fin G.nE → ℕ) :=
  (RoundedOracleVisits.measuredSites hn hm d).map fun a => queryAt d a.rays

theorem queries_length (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    (queries hn hm d).length = (RoundedGridReply.original hn hm d).2.1 := by
  simpa only [queries, List.length_map, RoundedOracleVisits.sites_eq] using
    ProjectionSearchBits.count_sites hn hm d

private def scaled (G : Network n m) (b : Fin G.nE → ℕ) : List ℚ :=
  let s := BoundedMultipliers.scaleWork (rows G).length (ratio b)
  let q := Newton.scale s.value (cp G b)
  (List.finRange (dim G)).map fun j => q[j.val]

/-- Chronological subsequence of the writes for this price certificate. -/
private def certificateEvents (G : Network n m) (b : Fin G.nE → ℕ) : List ℚ :=
  PricingRunWrites.events G b ++ MultiplierScaleExecution.writes G b ++
    scaled G b ++ MultiplierExecutionWrites.atQuery G b

def queryEvents (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : List ℚ :=
  certificateEvents G b ++ ArcDepositExecution.writes G (RoundedGridReply.weights hn hm b) ++
    GridQuantizationExecution.writes hn hm b

def events (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : List ℚ :=
  (queries hn hm d).flatMap (queryEvents hn hm)

/-- Total two-phase Newton charge, before the additional multiplier solve. -/
theorem price_events_length (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    ((queries hn hm d).flatMap (PricingRunWrites.events G)).length =
      ((queries hn hm d).map fun b => (RoundedWork.pricePoint G (cp G b) (ratio b)).ops).sum := by
  induction queries hn hm d with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      PricingRunWrites.events_length, ih]

private def certificateOther (G : Network n m) (b : Fin G.nE → ℕ) : ℕ :=
  128*(QueryBudget.graphSize G)^2 + MultiplierScaleExecution.otherOps G b +
    (Prepared.compile G).ops + 6

private theorem certificate_charge (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (RoundedGridReply.extraction hn hm b).certificateOps =
      (certificateEvents G b).length + certificateOther G b := by
  rw [(RoundedGridReply.extraction hn hm b).certificate_eq]
  simp only [certificateEvents, List.length_append, PricingRunWrites.events_length, scaled,
    List.length_map, List.length_finRange, certificateOther, RoundedPriceCertificate.measuredSolve]
  have mass := MultiplierExecutionWrites.atMeasuredQuery_length G b
  have scaleCost := MultiplierScaleExecution.charge G b
  dsimp only [cp, ratio] at *
  omega

/-- The remaining physical work peels and trims paths from integer counts.
The separate certificate allowance includes reading the labels. -/
def remainingOps (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : ℕ :=
  let K := GridArcs.denominator G
  let w := RoundedGridReply.weights hn hm b
  let quant := GridPricing.quantizedTable G K (BoundedQuery.upper b) (netTable G w).value
  certificateOther G b + ArcDepositExecution.otherOps G w + GridQuantizationExecution.otherOps hn hm b +
    RoundedGridReply.integerExtractionOps G b K quant.values

private theorem one_charge (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let x := RoundedGridReply.extraction hn hm b
    x.certificateOps + x.ops = (queryEvents hn hm b).length + remainingOps hn hm b := by
  dsimp only
  rw [certificate_charge, (RoundedGridReply.extraction hn hm b).ops_eq,
    ArcDepositExecution.charge, GridQuantizationExecution.charge hn hm b]
  simp only [queryEvents,List.length_append,remainingOps]
  omega

/-- Reconcile the trace with the actual oracle counter. There is one
certificate and one physical extraction per visited query. -/
theorem oracle_charge (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    (RoundedGridReply.measuredOriginal hn hm d).oracleOps =
      (events hn hm d).length + ((queries hn hm d).map (remainingOps hn hm)).sum := by
  rw [RoundedOracleVisits.oracle_cost_eq]
  simp only [events, queries, RoundedOracleVisits.sites_eq, List.map_map, Function.comp_def]
  induction ProjectionSearchBits.sites hn hm d with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons]
    have eqn := one_charge hn hm (queryAt d a.rays)
    dsimp only at eqn
    rw [eqn, ih]
    omega

/-- Bound the number of entries using the physical graph size alone. -/
theorem length_bound (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (events hn hm d).length ≤ 2000000000000000*s^4*(1+Nat.clog 2 s)^6 := by
  have total := (RoundedOracleCost.original_work hn hm d).2.2
  have count := oracle_charge hn hm d
  dsimp only at total ⊢
  omega

set_option maxHeartbeats 1000000 in
private theorem certificate_width {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ z ∈ certificateEvents G (queryAt d a.rays), InputPolynomial.numdenWidth z ≤ W+1 := by
  intro z hz
  rcases List.mem_append.mp hz with first | mass
  · rcases List.mem_append.mp first with before | inScale
    · rcases List.mem_append.mp before with inPrice | inLoop
      · exact PricingRunWrites.outer stages d mode a ha z inPrice
      · exact (MultiplierScaleExecution.outer stages d mode a ha z inLoop).trans (Nat.le_succ _)
    · dsimp only [scaled] at inScale
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp inScale
      obtain ⟨w,hw,h⟩ := stages.outer
      have coords := ((h d mode a ha).query.newton .readout).objective j
      rw [BoundedMultipliers.scaleWork_value]
      exact (fits_length coords).trans (by omega)
  · exact MultiplierExecutionWrites.outer stages d mode a ha z mass

private theorem one_width {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ z ∈ queryEvents hn hm (queryAt d a.rays), InputPolynomial.numdenWidth z ≤ W+2 := by
  intro z hz
  rcases List.mem_append.mp hz with before | grid
  · rcases List.mem_append.mp before with cert | arc
    · exact (certificate_width stages d mode a ha z cert).trans (Nat.le_succ _)
    · exact (ArcDepositExecution.outer_write stages d mode a ha z arc).trans (Nat.le_succ _)
  · exact GridQuantizationExecution.outer_write stages d mode a ha z grid

/-- Choose one polynomial before either solver chooses its queries. The
same constants cover every entry of the search trace on the original
capacities and on their doubles. -/
theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      ∀ d : Fin G.nE → ℕ, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
        (RoundedGridReply.measuredOriginal hn hm d).oracleOps =
          (events hn hm d).length + ((queries hn hm d).map (remainingOps hn hm)).sum ∧
        ∀ z ∈ events hn hm d, InputPolynomial.numdenWidth z ≤ A*(InputPolynomial.input G c)^k := by
  obtain ⟨A,k,stages⟩ := RoundedRunBounds.original
  refine ⟨A+2,k,?_⟩
  intro n m hn hm G c d mode
  refine ⟨oracle_charge hn hm d,?_⟩
  intro z hz
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  rw [RoundedOracleVisits.sites_eq] at ha
  have bound := one_width (stages hn hm G c) d mode a ha z mem
  have pos : 0<InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  have power := pow_pos pos k
  rw [Nat.add_mul, Nat.two_mul]
  omega

end Multiflow.DoubleClique.OriginalSearchWrites
