import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
import Multiflow.Complexity.Pricing.DoubleCliqueScalarReadRegisters

/-! The large-capacity outer search constructs a different integer query
at every projection. The reply retains the same label that is rounded from
the final Newton point. A polynomial in the original input controls each
candidate score, partial bill and rational threshold in these actual calls. -/
namespace Multiflow.DoubleClique.OriginalScalarRead
open OptimizedPricing SparseNewton Barrier ProjectionInputBits ProjectionQueryBits
open RecursiveRoundedPriceBits ProjectionSearchBits InputPolynomial
open Island Island.EdgePriceQuery
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ} {G : Network n m}

theorem reply_is_report (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (RoundedGridReply.reply hn hm b).label = (RoundedScalar.report hn hm b).value.1 := by
  rw [RoundedGridReply.reply_label]
  unfold RoundedScalar.report RoundedPriceCertificate.solve
  simp only [RoundedWork.pricePoint_value _ _ _ (objective_budget b _ (BoundedQuery.le_upper b))]

private theorem score_poly :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ),
      (G.nE+1)*(4*cap G)≤C*(input G c)^k := by
  refine ⟨512*4*5^5,11,?_⟩
  intro n m G c
  let S := input G c
  have pos : 1≤S := by unfold S input; omega
  have e : G.nE+1 ≤ S := by unfold S input; omega
  have count := QueryBudget.terminal_count G
  have logn := Nat.log2_le_self n
  have logm := Nat.log2_le_self m
  have axes : 1+SparseNewton.k n m≤5*S := by unfold SparseNewton.k S input; omega
  have phys : 1+G.nV+G.nE≤S := by unfold S input; omega
  have graph : QueryBudget.graphSize G≤5*S^2 := by
    change (1+SparseNewton.k n m)*(1+G.nV+G.nE)≤5*S^2
    exact (Nat.mul_le_mul axes phys).trans_eq (by ring)
  calc
    _ ≤ S*(4*(2^9*(5*S^2)^5)) :=
      Nat.mul_le_mul e (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left graph 5)))
    _ = _ := by change _ = _*S^11; ring

/-- All endpoint, distance, candidate, and scoring registers for this outer
query, with the identity of the label consumed by the projection loop. -/
def Registers (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let reply := RoundedGridReply.reply hn hm b
  let out := (RoundedScalar.report hn hm b).value
  ScalarReadRegisters.Registers hn hm b W ∧ reply.label=out.1 ∧ out.2=bill b reply.label

private theorem round (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : ProjectionExecution.Visit G)
    (B W : ℕ) (source : RoundRegisters hn hm c v B)
    (coord : 4*B+24 ≤ W) (capacity : (G.nE+1)*(4*cap G) ≤ W) :
    Registers hn hm (queryAt c v.rays) W := by
  let b := queryAt c v.rays
  have final := (source.query.newton .readout).position
  have eqLabel := reply_is_report hn hm b
  refine ⟨?_,eqLabel,?_⟩
  · apply ScalarReadRegisters.registers hn hm b (B:=B+1) (U:=cap G)
    · dsimp only
      intro i
      rw [RoundedWork.pricePoint_value _ _ _ (objective_budget b _ (BoundedQuery.le_upper b))]
      exact fits_length (final i)
    · omega
    · intro e
      have ub := ProjectionQueryBits.upper_le b (queryAt_legal c v.rays v.dimension)
      exact (BoundedQuery.le_upper b e).trans (by omega)
    · have one : 1 ≤ G.nE+1 := by omega
      exact (by simpa using (Nat.mul_le_mul_right (4*cap G) one) :
        4*cap G ≤ (G.nE+1)*(4*cap G)).trans capacity
    · exact (Nat.mul_le_mul_right _ (Nat.le_succ G.nE)).trans capacity
  · rw [eqLabel]; rfl

/-- Both loops are run on the original graph; general capacities are
doubled before the first projection. The same constants cover both. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let W := C*(input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      (∀ v∈sites hn hm c, Registers hn hm (queryAt c v.rays) W) ∧
      (∀ v∈sites hn hm d, Registers hn hm (queryAt d v.rays) W) := by
  obtain ⟨A,j,outer⟩ := outer_search_polynomial
  obtain ⟨B,k,score⟩ := score_poly
  refine ⟨4*A+24+B,max j k,?_⟩
  intro n m hn hm G c
  let S := input G c
  have pos : 0<S := by unfold S input; omega
  have one : 1≤S^(max j k) := one_le_pow₀ pos
  obtain ⟨half,quarter⟩ := outer hn hm G c
  have price : A*S^j ≤ A*S^(max j k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..))
  have charges : (G.nE+1)*(4*cap G) ≤ B*S^(max j k) :=
    (score G c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..)))
  let W := (4*A+24+B)*S^(max j k)
  have coord : 4*(A*S^j)+24≤W := by
    unfold W; simp only [Nat.add_mul,Nat.mul_assoc]; omega
  have counts : (G.nE+1)*(4*cap G)≤W := charges.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  exact ⟨fun v mem => round hn hm c v _ W (half v mem) coord counts,
    fun v mem => round hn hm _ v _ W (quarter v mem) coord counts⟩

end Multiflow.DoubleClique.OriginalScalarRead
