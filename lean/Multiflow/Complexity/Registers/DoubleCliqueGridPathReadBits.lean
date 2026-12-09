import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits

/-! The grid oracle decomposes each axis into integer path counts. It joins
the rows and enforces the scaled physical capacities before it returns a
reply to the price search. Follow each remaining capacity and each path
count through this last sweep, including rows later discarded. -/
namespace Multiflow.DoubleClique.GridPathReadBits

open OptimizedPricing SparseNewton SparseNewton.RowDual GeneratorAssembly RawPaths
open ProjectionQueryBits ProjectionSearchBits
open private numerator from Multiflow.Optimization.Rounding.DoubleCliqueGridPricing
open private countedEdge countedSweep probe from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityTrim
open private row_le_loadUnits uses_some_edge reduced_le from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

variable {n m : ℕ} {G : Network n m}

private def axis (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :=
  let t := GridPricing.integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (RoundedGridReply.weights hn hm b)).value
  fun i : Coordinate n m => ((GridPricing.completeAxes G (numerator t))[number i]).1.1

def beforeTrim (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : Counts G :=
  (IntegerReply.axisList number.symm (axis hn hm b)).flatten

/-- The counted trimming program, on these exact axis rows, produces the
path table actually returned by the rounded oracle. -/
theorem reply_rows (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (RoundedGridReply.reply hn hm b).paths =
      (CapacityTrim.trimCounted (fun e => GridArcs.denominator G*b e) (beforeTrim hn hm b)).1 :=
  RoundedGridReply.reply_paths hn hm b

def CountFits (K W w : ℕ) : Prop :=
  w.size ≤ W ∧ ((w:ℚ)/K).num.natAbs.size ≤ W ∧ ((w:ℚ)/K).den.size ≤ W

private theorem countFits {K W w : ℕ} (pos : 0<K) (grid : K.size≤W) (h : w.size≤W) :
    CountFits K W w := by
  obtain ⟨num,den⟩ := reduced_le w K pos
  exact ⟨h,(Nat.size_le_size num).trans h,(Nat.size_le_size den).trans grid⟩

/-- At a used edge the two operands give exactly the new count and the
next remaining capacity. Rows missing the edge carry their count through. -/
def EdgeRegisters (K W : ℕ) (e : Fin G.nE) : Counts G → ℕ → Prop
  | [], rem => CountFits K W rem
  | (p,w)::ps,rem =>
    CountFits K W w ∧ CountFits K W rem ∧
      if (probe e p.steps).1 then CountFits K W (min w rem) ∧ CountFits K W (rem-w) ∧
        EdgeRegisters K W e ps (rem-w)
      else EdgeRegisters K W e ps rem

def SweepRegisters (K W : ℕ) (b : Fin G.nE → ℕ) : List (Fin G.nE) → Counts G → Prop
  | [], ps => ∀ z∈ps, CountFits K W z.2
  | e::es,ps => EdgeRegisters K W e ps (b e) ∧
      SweepRegisters K W b es (countedEdge e ps (b e)).1

private theorem edge_bound {K W rem : ℕ} (pos : 0<K) (grid : K.size≤W)
    (e : Fin G.nE) (ps : Counts G)
    (weights : ∀ z∈ps, z.2.size ≤ W) (room : rem.size ≤ W) :
    EdgeRegisters K W e ps rem ∧ ∀ z∈(countedEdge e ps rem).1, z.2.size ≤ W := by
  induction ps generalizing rem with
  | nil => exact ⟨countFits pos grid room, by simp [countedEdge]⟩
  | cons z ps ih =>
    rcases z with ⟨p,w⟩
    have old := weights (p,w) List.mem_cons_self
    have tail : ∀ z∈ps, z.2.size ≤ W := fun z h => weights _ (List.mem_cons_of_mem _ h)
    have small : (min w rem).size ≤ W := (Nat.size_le_size (min_le_left ..)).trans old
    have next : (rem-w).size ≤ W := (Nat.size_le_size (Nat.sub_le ..)).trans room
    simp only [EdgeRegisters,countedEdge]
    cases h : (probe e p.steps).1 with
    | false =>
      obtain ⟨reg,kept⟩ := ih tail room
      simp only [Bool.false_eq_true,if_false,Prod.fst]
      refine ⟨⟨countFits pos grid old,countFits pos grid room,reg⟩,?_⟩
      intro z mem; rcases List.mem_cons.mp mem with rfl | mem
      · exact old
      · exact kept z mem
    | true =>
      obtain ⟨reg,kept⟩ := ih tail next
      simp only [if_true,Prod.fst]
      refine ⟨⟨countFits pos grid old,countFits pos grid room,countFits pos grid small,countFits pos grid next,reg⟩,?_⟩
      intro z mem; rcases List.mem_cons.mp mem with rfl | mem
      · exact small
      · exact kept z mem

private theorem sweep_bound {K W : ℕ} (pos : 0<K) (grid : K.size≤W)
    (b : Fin G.nE→ℕ) (room : ∀ e, (b e).size≤W) (es : List (Fin G.nE)) (ps : Counts G)
    (weights : ∀ z∈ps, z.2.size ≤ W) : SweepRegisters K W b es ps := by
  induction es generalizing ps with
  | nil => exact fun z hz => countFits pos grid (weights z hz)
  | cons e es ih =>
    obtain ⟨reg,kept⟩ := edge_bound pos grid e ps weights (room e)
    exact ⟨reg,ih _ kept⟩

private theorem axis_bound (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (i : Coordinate n m) {z : Route G × ℕ} (mem : z ∈ axis hn hm b i) :
    z.2.size ≤ (GridArcs.denominator G).size + (BoundedQuery.upper b + 1).size := by
  let K := GridArcs.denominator G
  let t := GridPricing.integerTable G K (BoundedQuery.upper b) (netTable G (RoundedGridReply.weights hn hm b)).value
  let J := numerator t
  have same : axis hn hm b i = GridProjection.axisRows G (J i) := by
    change ((GridPricing.completeAxes G J)[number i]).1.1 = _
    rw [GridPricing.complete_get,Equiv.symm_apply_apply]
    exact (GridPeelWork.axisReport_spec G (J i)).1
  obtain ⟨e,used⟩ := uses_some_edge z.1
  have units := row_le_loadUnits (same ▸ mem) used
  have le : loadUnits (GridProjection.axisRows G (J i)) e ≤ (J i e).natAbs := by
    have h := GridProjection.axisRows_load G (J i) e
    have cast : (loadUnits (GridProjection.axisRows G (J i)) e : ℚ) ≤ ((J i e).natAbs : ℚ) := by
      simpa [Int.cast_natAbs] using h
    exact_mod_cast cast
  exact (Nat.size_le_size (units.trans le)).trans (RoundedGridReply.quantized_arc_bits hn hm b i e)

private theorem product_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

def Registers (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let K := GridArcs.denominator G
  let xs := beforeTrim hn hm b
  (∀ z∈xs, CountFits K W z.2) ∧
    (∀ e, CountFits K W (K*b e)) ∧
    SweepRegisters K W (fun e => K*b e) (List.finRange G.nE) xs ∧
    (RoundedGridReply.reply hn hm b).paths = (CapacityTrim.trimCounted (fun e => K*b e) xs).1

theorem read_registers (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) {W : ℕ}
    (limit : (GridArcs.denominator G).size + (BoundedQuery.upper b+1).size ≤ W) :
    Registers hn hm b W := by
  let K := GridArcs.denominator G
  have grid : K.size ≤ W := (Nat.le_add_right ..).trans limit
  have row : ∀ z∈beforeTrim hn hm b, z.2.size ≤ W := by
    intro z hz
    obtain ⟨xs,hxs,inxs⟩ := List.mem_flatten.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
    exact (axis_bound hn hm b (number.symm i) inxs).trans limit
  have room (e : Fin G.nE) : (K*b e).size ≤ W :=
    (product_size K _).trans ((Nat.add_le_add_left
      (Nat.size_le_size ((BoundedQuery.le_upper b e).trans (Nat.le_succ _))) _).trans limit)
  exact ⟨fun z h => countFits (GridArcs.denominator_pos G) grid (row z h),
    fun e => countFits (GridArcs.denominator_pos G) grid (room e),
    sweep_bound (GridArcs.denominator_pos G) grid _ room _ _ row,reply_rows hn hm b⟩

open private ProjectionInputBits.width ProjectionInputBits.width_polynomial
  ProjectionInputBits.Site ProjectionInputBits.Site.mk ProjectionInputBits.height ProjectionInputBits.prec
  from Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits

set_option maxHeartbeats 800000 in
/-- Each actual outer price query, on either capacity table, feeds a grid
whose entire count sweep is bounded by one polynomial of the original input. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      (∀ a∈sites hn hm c, Registers hn hm (queryAt c a.rays) W) ∧
        (∀ a∈sites hn hm d, Registers hn hm (queryAt d a.rays) W) := by
  obtain ⟨C,k,poly⟩ := ProjectionInputBits.width_polynomial
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  have run (v : Fin G.nE → ℕ) (a : ProjectionExecution.Visit G) :
      Registers hn hm (queryAt v a.rays) (C*(InputPolynomial.input G c)^k) := by
    apply read_registers
    have upper := Nat.size_le_size (upper_le _ (queryAt_legal v a.rays a.dimension))
    have bound : ProjectionInputBits.width G (ProjectionInputBits.prec c) a.rays.length ≤ C*(InputPolynomial.input G c)^k :=
      poly (ProjectionInputBits.Site.mk n m G c a.rays.length a.dimension)
    apply le_trans _ bound
    dsimp only [ProjectionInputBits.width]
    omega
  exact ⟨fun a _ => run _ a,fun a _ => run _ a⟩

end Multiflow.DoubleClique.GridPathReadBits
