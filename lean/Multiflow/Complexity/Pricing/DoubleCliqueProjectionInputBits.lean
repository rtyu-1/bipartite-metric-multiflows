import Multiflow.Complexity.Pricing.DoubleCliqueProjectionSearchBits
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! Polynomial bit bounds for the physical rounds of the original pricing
search. The size parameter uses the capacity table before doubling. -/
namespace Multiflow.DoubleClique.ProjectionInputBits

open CapacityRays RawPriceProgress RawPriceLoop OptimizedPricing SparseNewton
open ProjectionGramBits ProjectionLayerBits ProjectionSearchBits ProjectionQueryBits
open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmeticSparse
open Barrier.RoundedSchedule (phaseStepBound callPositionBits geometryBits seedBits)
open private RecursivePriceScope.widen_trace from Multiflow.Complexity.Registers.DoubleCliqueRecursiveRegisterScope
open private Frame Frame.nil Frame.cons Decomp applyFrame frame from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private PolynomialWidths.Bounded PolynomialWidths.const PolynomialWidths.add
  PolynomialWidths.mul PolynomialWidths.pow PolynomialWidths.mono PolynomialWidths.bits PolynomialWidths.sqrt PolynomialWidths.cg_trace PolynomialWidths.cg_solution
  from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

variable {n m : ℕ} {G : Network n m}

private structure Site where
  n : ℕ
  m : ℕ
  G : Network n m
  c : Fin G.nE → ℕ
  r : ℕ
  rle : r ≤ G.nE

private def height (p : Site) := InputPolynomial.input p.G p.c
private def prec (c : Fin G.nE → ℕ) := (Finset.univ.sup c).size+1

private def oracleWidth (G : Network n m) :=
  let H := newtonBits G
  let rows := (SparseNewton.rows G).length
  let d := dim G
  let L := systemBits rows H
  let S := TraceBits.searchBits d d L
  H + (H+(rows+1)*(3*(H+1)+10)+2) + ((3*L+1)*(d+1)) +
    TraceBits.traceBits d d L + ((rows+1)*(4+3*(S+1)+2*(3*(H+1)+6))+1) +
    massBits G + arcBits G + quantizationBits G +
    (H+cgCoordinateBits d d L+1) + (geometryBits G+H+9)

private def width (G : Network n m) (L r : ℕ) :=
  let A := projectionBits G.nE L
  let H := PhysicalPricing.allowance G
  let D := (GridArcs.denominator G).size
  let B := (cap G).size
  layerBits G.nE A + (A+A) + RawProjectionBits.queryBits G.nE H r (A+A) +
    (A+A+2)*G.nE + (B+(D+B+D)+2) + (threshold G.nE).size + oracleWidth G

local macro "polynomial" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply PolynomialWidths.const
    | with_reducible apply PolynomialWidths.add (by assumption)
    | with_reducible apply PolynomialWidths.mul
    | with_reducible apply PolynomialWidths.pow
    | with_reducible apply PolynomialWidths.bits
    | with_reducible apply PolynomialWidths.sqrt)

set_option maxHeartbeats 1200000 in
private theorem width_polynomial :
    PolynomialWidths.Bounded height (fun p => width p.G (prec p.c) p.r) := by
  have pos (p : Site) : 0 < height p := by unfold height InputPolynomial.input; omega
  have self : PolynomialWidths.Bounded height height := ⟨1,1,by simp⟩
  have E : PolynomialWidths.Bounded height (fun p => p.G.nE) :=
    PolynomialWidths.mono self (fun p => by unfold height InputPolynomial.input; omega)
  have V : PolynomialWidths.Bounded height (fun p => p.G.nV) :=
    PolynomialWidths.mono self (fun p => by unfold height InputPolynomial.input; omega)
  have L : PolynomialWidths.Bounded height (fun p => prec p.c) :=
    PolynomialWidths.mono self (fun p => by unfold prec height InputPolynomial.input; omega)
  have r : PolynomialWidths.Bounded height (fun p => p.r) :=
    PolynomialWidths.mono E (fun p => p.rle)
  have K : PolynomialWidths.Bounded height (fun p => k p.n p.m) := by
    apply PolynomialWidths.mono (g := fun p => height p + 3) (by polynomial)
    intro p
    have vertices := QueryBudget.terminal_count p.G
    have hn := Nat.log2_le_self p.n
    have hm := Nat.log2_le_self p.m
    unfold k height InputPolynomial.input
    omega
  have H : PolynomialWidths.Bounded height (fun p => PhysicalPricing.allowance p.G) := by
    unfold PhysicalPricing.allowance; polynomial
  have T : PolynomialWidths.Bounded height (fun p => threshold p.G.nE) := by
    unfold threshold; polynomial
  have R : PolynomialWidths.Bounded height (fun p => radius p.G.nE (PhysicalPricing.allowance p.G)) := by
    unfold radius; polynomial
  have P : PolynomialWidths.Bounded height (fun p => penalty p.G.nE (PhysicalPricing.allowance p.G)) := by
    unfold penalty; polynomial
  have Q : PolynomialWidths.Bounded height (fun p => RawStepWork.queryLimit p.G.nE (PhysicalPricing.allowance p.G) p.r) := by
    unfold RawStepWork.queryLimit; polynomial
  have logQ : PolynomialWidths.Bounded height (fun p =>
      (RawStepWork.queryLimit p.G.nE (PhysicalPricing.allowance p.G) p.r).log2) :=
    PolynomialWidths.mono Q (fun _ => Nat.log2_le_self _)
  have A : PolynomialWidths.Bounded height (fun p => projectionBits p.G.nE (prec p.c)) := by
    unfold projectionBits; polynomial
  have graph : PolynomialWidths.Bounded height (fun p => QueryBudget.graphSize p.G) := by
    unfold QueryBudget.graphSize; polynomial
  have D : PolynomialWidths.Bounded height (fun p => (GridArcs.denominator p.G).size) := by
    unfold GridArcs.denominator; polynomial
  have B : PolynomialWidths.Bounded height (fun p => (cap p.G).size) := by
    unfold cap; polynomial
  have C : PolynomialWidths.Bounded height (fun p => cap p.G) := by
    unfold cap; polynomial
  have den : PolynomialWidths.Bounded height (fun p => GridArcs.denominator p.G) := by
    unfold GridArcs.denominator; polynomial
  have dimB : PolynomialWidths.Bounded height (fun p => dim p.G) := by
    unfold dim; polynomial
  have rowsB : PolynomialWidths.Bounded height (fun p => (rows p.G).length) := by
    simp only [row_count]; polynomial
  have ratio : PolynomialWidths.Bounded height (fun p => ratioBound p.G) := by
    unfold ratioBound BoundedQuery.ratio; polynomial
  have obj : PolynomialWidths.Bounded height (fun p => objectiveBits p.G) := by
    unfold objectiveBits; polynomial
  have blockB : PolynomialWidths.Bounded height (fun p => Newton.Schedule.block (rows p.G).length) := by
    unfold Newton.Schedule.block; polynomial
  have steps : PolynomialWidths.Bounded height (fun p => phaseStepBound p.G (ratioBound p.G)) := by
    unfold phaseStepBound Barrier.coolingRatio; polynomial
  have geo : PolynomialWidths.Bounded height (fun p => geometryBits p.G) := by
    unfold geometryBits; polynomial
  have seed : PolynomialWidths.Bounded height (fun p => seedBits p.G) := by
    unfold seedBits systemBits; polynomial
  have position : PolynomialWidths.Bounded height (fun p => callPositionBits p.G (ratioBound p.G) (objectiveBits p.G)) := by
    unfold callPositionBits; polynomial
  have scale : PolynomialWidths.Bounded height (fun p => RoundedPriceCertificate.scaleBits p.G (ratioBound p.G)) := by
    unfold RoundedPriceCertificate.scaleBits; polynomial
  have newton : PolynomialWidths.Bounded height (fun p => newtonBits p.G) := by
    unfold newtonBits RoundedPriceCertificate.readInputBits; polynomial
  have system : PolynomialWidths.Bounded height (fun p => systemBits (rows p.G).length (newtonBits p.G)) := by
    unfold systemBits; polynomial
  let d := fun p : Site => dim p.G
  let l := fun p : Site => systemBits (rows p.G).length (newtonBits p.G)
  have sol := PolynomialWidths.cg_solution pos dimB dimB system
  have trace := PolynomialWidths.cg_trace pos dimB dimB system
  have res : PolynomialWidths.Bounded height (fun p => TraceBits.residualBits (d p) (d p) (l p)) := by
    unfold TraceBits.residualBits; polynomial
  have normB : PolynomialWidths.Bounded height (fun p => TraceBits.normBits (d p) (d p) (l p)) := by
    unfold TraceBits.normBits; polynomial
  have search : PolynomialWidths.Bounded height (fun p => TraceBits.searchBits (d p) (d p) (l p)) := by
    unfold TraceBits.searchBits TraceBits.increment; polynomial
  have mass : PolynomialWidths.Bounded height (fun p => massBits p.G) := by
    unfold massBits RoundedPriceCertificate.massBits
    change PolynomialWidths.Bounded height (fun p => 3*(cgCoordinateBits (d p) (d p) (l p)+1) +
        2*(3*(newtonBits p.G+1)+6) + RoundedPriceCertificate.scaleBits p.G (ratioBound p.G)+2)
    unfold cgCoordinateBits; polynomial
  have arc : PolynomialWidths.Bounded height (fun p => arcBits p.G) := by
    unfold arcBits; polynomial
  have depth : PolynomialWidths.Bounded height (fun p => (GridArcs.denominator p.G*cap p.G).log2) :=
    PolynomialWidths.mono (PolynomialWidths.mul den C) (fun _ => Nat.log2_le_self _)
  have quantize : PolynomialWidths.Bounded height (fun p => quantizationBits p.G) := by
    unfold quantizationBits; polynomial
  have oracle : PolynomialWidths.Bounded height (fun p => oracleWidth p.G) := by
    unfold oracleWidth cgCoordinateBits; polynomial
  unfold width RawProjectionBits.queryBits RawProjectionBits.workingBits RawProjectionBits.parameterBits layerBits
  polynomial

private theorem dot_widen {d a b : ℕ} {v w : Fin d → ℚ} (h : DotBounds v w a) (ab : a≤b) :
    DotBounds v w b :=
  ⟨fun i => (h.term i).widen ab, fun l hl => (h.partialSum l hl).widen ab, h.total.widen ab⟩

private theorem layer_widen {a b : ℕ} {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    {old : Decomp rs x} {pivot : Decomp rs (column r)} (h : LayerBounds old pivot a) (ab : a≤b) :
    LayerBounds old pivot b := by
  obtain ⟨k,hv,hw⟩ := h.update
  exact ⟨dot_widen h.numerator ab,dot_widen h.denominator ab,k.widen ab,
    fun i => ⟨((hv i).1).widen ab,((hv i).2).widen ab⟩,
    fun i => ⟨((hw i).1).widen ab,((hw i).2).widen ab⟩⟩

private theorem apply_widen {a b : ℕ} {rs : List (Ray G)} (f : Frame G rs) (x : Fin G.nE → ℚ)
    (h : ApplicationBounds f x a) (ab : a≤b) : ApplicationBounds f x b := by
  induction f with
  | nil => trivial
  | cons _ rest _ ih => exact ⟨ih h.1,layer_widen h.2 ab⟩

private theorem build_widen {a b : ℕ} (rs : List (Ray G)) (h : ConstructionBounds rs a)
    (ab : a≤b) : ConstructionBounds rs b := by
  induction rs with
  | nil => trivial
  | cons _ rs ih => exact ⟨ih h.1,apply_widen _ _ h.2 ab⟩

/-- The normalization scalar, its quotients, the measured integer queries and
all the partial sums used to select a path or slack column. -/
def DirectionRegisters {c : Fin G.nE → ℕ} {rs : List (Ray G)} (W : ℕ) :
    Direction G c rs → Prop
  | .zero .. => True
  | .move old _ u a .. =>
      Fits W a ∧ (∀ e, Fits W (u e)) ∧
      (∀ e : Fin G.nE,
        (RawProjectionBits.movingTrace old u (PhysicalPricing.allowance G) e).1 =
          (query old u (PhysicalPricing.allowance G) e).1 ∧
        ∀ z ∈ (RawProjectionBits.movingTrace old u (PhysicalPricing.allowance G) e).2, Fits W z) ∧
      (∀ r : Ray G, ∀ s : Finset (Fin G.nE), Fits W (∑ e ∈ s, u e*r.column e))

private theorem direction_widen {c : Fin G.nE → ℕ} {rs : List (Ray G)} {L W : ℕ}
    (dir : Direction G c rs) (h : DirectionBounds (projectionBits G.nE L) (PhysicalPricing.allowance G) dir)
    (cap : width G L rs.length≤W) : DirectionRegisters W dir := by
  let A := projectionBits G.nE L
  cases dir with
  | zero => trivial
  | move old same u a pos dec orth unit norm =>
    obtain ⟨ha,hu,hq,hd⟩ := h
    dsimp only [width] at cap
    refine ⟨ha.widen (by omega),fun e => (hu e).widen (by omega),
      fun e => ⟨(hq e).1,fun z hz => ((hq e).2 z hz).widen (by omega)⟩,?_⟩
    intro r s
    have len : s.card ≤ G.nE := by simpa using s.card_le_univ
    have mul := Nat.mul_le_mul_left (A+A+2) len
    exact (hd r s).widen (by dsimp only [A] at mul; omega)

open private BitRounding.Bisection.width BitRounding.Bisection.width_succ
  BitRounding.Bisection.cell_bits from Multiflow.Optimization.Rounding.DoubleCliqueDyadicBisection
open private Barrier.RoundedSchedule.fits_of_bits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace

/-- Each binary comparison selects a half of the previous interval. Its
endpoints lie on the same scaled integer grid for every comparison input. -/
private theorem bisection_cell (x : ℚ) (i : ℕ) :
    let b := (BitRounding.Bisection.run x i).value
    ∃ j : ℕ, b.1 = (j:ℚ)*BitRounding.Bisection.width i ∧ b.2 = BitRounding.Bisection.width i ∧
      0≤b.1 ∧ b.1+b.2≤8 := by
  induction i with
  | zero => exact ⟨0,by norm_num [BitRounding.Bisection.run,BitRounding.Bisection.width]⟩
  | succ i ih =>
    let b := (BitRounding.Bisection.run x i).value
    obtain ⟨j,grid,wide,nn,box⟩ := ih
    change b.1 = _ at grid
    change b.2 = _ at wide
    change 0≤b.1 at nn
    change b.1+b.2≤8 at box
    have hp : 0<b.2 := by rw [wide]; unfold BitRounding.Bisection.width; positivity
    change ∃ j : ℕ, (BitRounding.Bisection.step x b).value.1 = (j:ℚ)*BitRounding.Bisection.width (i+1) ∧
      (BitRounding.Bisection.step x b).value.2 = BitRounding.Bisection.width (i+1) ∧
      0≤(BitRounding.Bisection.step x b).value.1 ∧
      (BitRounding.Bisection.step x b).value.1 + (BitRounding.Bisection.step x b).value.2≤8
    rw [BitRounding.Bisection.step_value,BitRounding.Bisection.width_succ]
    by_cases sel : b.1+b.2/2 ≤ x
    · simp only [if_pos sel]
      refine ⟨2*j+1,?_,by rw [wide],by linarith,by linarith⟩
      rw [grid,wide]; push_cast; ring
    · simp only [if_neg sel]
      refine ⟨2*j,?_,by rw [wide],nn,by linarith⟩
      rw [grid]; push_cast; ring

private theorem reset_widths (x : ℚ) (i : ℕ) :
    let b := (BitRounding.Bisection.run x i).value
    BitRounding.Bisection.BoxBits i b.1 ∧ BitRounding.Bisection.BoxBits i b.2 ∧
      BitRounding.Bisection.BoxBits (i+1) (b.2/2) ∧ BitRounding.Bisection.BoxBits (i+1) (b.1+b.2/2) := by
  obtain ⟨j,grid,wide,nn,box⟩ := bisection_cell x i
  have hp : 0 < (BitRounding.Bisection.run x i).value.2 := by
    rw [wide]; unfold BitRounding.Bisection.width; positivity
  refine ⟨BitRounding.Bisection.cell_bits i j _ grid nn (by linarith),?_,?_,?_⟩
  · exact BitRounding.Bisection.cell_bits i 1 _ (by simpa using wide) hp.le (by linarith)
  · apply BitRounding.Bisection.cell_bits (i+1) 1
    · simp [wide,BitRounding.Bisection.width_succ]
    · linarith
    · linarith
  · apply BitRounding.Bisection.cell_bits (i+1) (2*j+1)
    · rw [grid,wide,BitRounding.Bisection.width_succ]; push_cast; ring
    · linarith
    · linarith

private theorem num_length {W : ℕ} {x : ℚ} (h : Fits W x) : x.num.natAbs.size ≤ W+1 := by
  have num := h.1
  rw [←Int.natCast_natAbs] at num
  have natBound : x.num.natAbs≤2^W := by exact_mod_cast num
  exact (Nat.size_le_size natBound).trans_eq (Nat.size_pow (n:=W))

/-- Registers used by a single Newton direction in either pricing phase,
the change of objective or the final multiplier readout. -/
structure NewtonRegisters (G : Network n m) (x q : Multiflow.AlgorithmArithmeticSparse.Vec (dim G))
    (W : ℕ) : Prop where
  position : ∀ i : Fin (dim G), Fits W x[i.val]
  objective : ∀ i : Fin (dim G), Fits W q[i.val]
  prepareRhs : ∀ (r : Constraint (dim G)), r ∈ rows G → ∀ h t (j : Fin (dim G)),
    let rs := (prepare x (rows G)).value
    let s := (minus (gather x r.terms 0).value r.rhs).value
    let w := (quotient 1 s).value
    let y := (Newton.rhs (rs.take h) q).value
    Fits W (-q[j.val]) ∧ Fits W (gather x (r.terms.take t) 0).value ∧
      Fits W s ∧ Fits W w ∧ Fits W y[j.val] ∧ Fits W (scatter w (r.terms.take t) y).value[j.val]
  shift : ∀ j : Fin (dim G), Fits W (Newton.shift x (Barrier.direction G x q).value)[j.val]
  mesh : Barrier.RoundedWork.MeshWidth G q W
  bisection : ∀ j : Fin (dim G), ∀ i, i ≤ Barrier.precisionUpper G q+3 →
    let y := (Newton.shift x (Barrier.direction G x q).value)[j.val]
    let b := (BitRounding.Bisection.run y i).value
    Fits W b.1 ∧ Fits W b.2 ∧ Fits W (b.2/2) ∧ Fits W (b.1+b.2/2)
  initial : let rhs := (Newton.rhs (cgRows G x) q).value
            TraceBits.DotTrace rhs rhs W
  conjugate : ∀ k, k+1≤dim G →
    let op := Newton.realize (cgRows G x)
    let s := TraceBits.run op (Newton.rhs (cgRows G x) q).value k
    s.rho≠0 → TraceBits.StepTrace op s W
  hessian : ∀ k, k≤dim G → ∀ (r : Constraint (dim G)), r ∈ rows G → ∀ u t (j : Fin (dim G)),
    let rs := cgRows G x
    let v := (TraceBits.run (Newton.realize rs) (Newton.rhs rs q).value k).p
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let y := (Newton.realize ((prepare x (rows G)).value.take u) v).value
    Fits W (gather v (r.terms.take t) 0).value ∧ Fits W sq ∧ Fits W w ∧
      Fits W y[j.val] ∧ Fits W (scatter w (r.terms.take t) y).value[j.val]

private theorem newton_registers {x q : Multiflow.AlgorithmArithmeticSparse.Vec (dim G)} {W : ℕ}
    (h : NewtonInput G x q) (bound : oracleWidth G≤W) : NewtonRegisters G x q W := by
  dsimp only [oracleWidth] at bound
  refine ⟨fun i => (h.position i).widen (by omega),fun i => (h.objective i).widen (by omega),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr u t j
    obtain ⟨a,b,c,d,e,f⟩ := prepare_rhs_intermediate_fits G x q _ h.position h.objective r hr u t j
    exact ⟨a.widen (by omega),b.widen (by omega),c.widen (by omega),
      d.widen (by omega),e.widen (by omega),f.widen (by omega)⟩
  · intro j
    obtain ⟨dn,dd⟩ := direction_bit_size_of_input G x q h.inside _ h.dimension h.position h.objective j
    have sum := Fits.addends (h.position j) (Barrier.RoundedSchedule.fits_of_bits dn dd)
    exact (by simpa [Newton.shift,coordinates] using sum : Fits _ _).widen (by omega)
  · obtain ⟨coord,scan,mesh⟩ := Barrier.RoundedWork.meshWidth_bound G q (newtonBits G+1)
      (fun i => num_length (h.objective i))
    exact ⟨fun i => (coord i).trans (by omega), fun a b e => (scan a b e).trans (by omega),
      fun a ha => (mesh a ha).trans (by omega)⟩
  · intro j i step
    let y := (Newton.shift x (Barrier.direction G x q).value)[j.val]
    obtain ⟨a,b,c,d⟩ := reset_widths y i
    have prec := Barrier.RoundedSchedule.precision_bound G q (newtonBits G+1)
      (fun t => num_length (h.objective t))
    have fit {t : ℕ} {z : ℚ} (box : BitRounding.Bisection.BoxBits t z) (lim : t ≤ i+1) : Fits W z :=
      Barrier.RoundedSchedule.fits_of_bits (box.1.trans (by omega)) (box.2.trans (by omega))
    exact ⟨fit a (Nat.le_succ _),fit b (Nat.le_succ _),fit c le_rfl,fit d le_rfl⟩
  · have d := h.initial_dot
    exact ⟨fun i => (d.product i).widen (by omega), fun l len => (d.partialSum l len).widen (by omega)⟩
  · intro k hk
    dsimp only
    intro live
    exact RecursivePriceScope.widen_trace (by omega) (h.cg_trace k hk live)
  · intro k hk r hr u t j
    obtain ⟨a,b,c,d,e⟩ := h.hessian_bits k hk r hr u t j
    exact ⟨a.widen (by omega),b.widen (by omega),c.widen (by omega),d.widen (by omega),e.widen (by omega)⟩

private theorem floor_widen {a b : ℕ} (ab : a≤b) (k : ℕ) (x : ℚ)
    (h : RoundedGridReply.FloorTrace a k x) : RoundedGridReply.FloorTrace b k x := by
  induction k generalizing x with
  | zero => exact ⟨h.1.widen ab,h.2⟩
  | succ k ih =>
    refine ⟨h.1.widen ab,h.2.1.widen ab,?_⟩
    have tail := h.2.2
    dsimp only at tail ⊢
    by_cases le : ((2^k : ℕ) : ℚ) ≤ x
    · simp only [if_pos le] at tail ⊢; exact ⟨tail.1,ih _ tail.2⟩
    · simp only [if_neg le] at tail ⊢; exact ⟨tail.1,ih _ tail.2⟩

open SparseNewton.RowDual
open private SparseNewton.RowDual.weightedNames SparseNewton.RowDual.accumulate from Multiflow.Optimization.Rounding.DoubleCliqueRowArcs

open private BoundedMultipliers.finalScale BoundedMultipliers.weights BoundedMultipliers.weights_get
  from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
open private RoundedPriceCertificate.readInputFits RoundedPriceCertificate.finalScale_fits
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private SparseNewton.slackFits SparseNewton.rhsFits SparseNewton.signedUnitFits
  from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
open private ProjectionQueryBits.mass_mono ProjectionQueryBits.ratio_le ProjectionQueryBits.objective_le
  from Multiflow.Complexity.Pricing.DoubleCliqueProjectionQueryBits

/-- The final dual weight, with the dot products, subtractions and divisions
performed by the actual row reader before writing that weight. -/
def MultiplierRegisters (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (j : Barrier.RowIndex G)
    (W : ℕ) : Prop :=
  let p := SparseValue.objectiveVector G b
  let B := BoundedQuery.ratio G (BoundedQuery.upper b)
  let x := Barrier.RoundedSchedule.pricePoint G p B
  let t := BoundedMultipliers.finalScale (rows G).length B
  let d := (Barrier.direction G x (Newton.scale t p)).value
  let r := Barrier.row G j
  let s := slack r x
  let a := rowDot r.terms d / s
  (∀ e ∈ r.terms, Fits W (scalar e.2 * x[e.1.val]) ∧ Fits W (scalar e.2 * d[e.1.val])) ∧
    (∀ ys, ys.Sublist r.terms → Fits W (rowDot ys x) ∧ Fits W (rowDot ys d)) ∧
    Fits W r.rhs ∧ Fits W s ∧ Fits W a ∧ Fits W (1-a) ∧ Fits W ((1-a)/s) ∧
    Fits W t ∧ Fits W (2*t) ∧ Fits W ((1-a)/s/(2*t)) ∧
    (RoundedPriceCertificate.solve hn hm b).mass[j] = (1-a)/s/(2*t)

private theorem read_multiplier (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (h : ReplyBits hn hm b) (ub : BoundedQuery.upper b ≤ cap G) (j : Barrier.RowIndex G)
    {W : ℕ} (bound : oracleWidth G ≤ W) : MultiplierRegisters hn hm b j W := by
  let p := SparseValue.objectiveVector G b
  let B := BoundedQuery.ratio G (BoundedQuery.upper b)
  let L := (2*BoundedQuery.upper b).size+1
  let H := RoundedPriceCertificate.readInputBits G B L
  let K := cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length H)
  let x := Barrier.RoundedSchedule.pricePoint G p B
  let t := BoundedMultipliers.finalScale (rows G).length B
  let q := Newton.scale t p
  let r := Barrier.row G j
  let d := (Barrier.direction G x q).value
  let s := slack r x
  have le : 3*(K+1)+2*(3*(H+1)+6)+RoundedPriceCertificate.scaleBits G B+2 ≤ W :=
    (ProjectionQueryBits.mass_mono (G:=G) (ProjectionQueryBits.ratio_le b ub)
      (ProjectionQueryBits.objective_le b ub)).trans (show ProjectionQueryBits.massBits G ≤ W by
        dsimp only [oracleWidth] at bound; omega)
  obtain ⟨hdim,hx,hq⟩ := RoundedPriceCertificate.readInputFits b
  have inside : Barrier.interior G x := (h.newton .readout).inside
  have hd (i : Fin (dim G)) : Fits K d[i.val] := by
    obtain ⟨u,v⟩ := direction_bit_size_of_input G x q inside H hdim hx hq i
    exact Barrier.RoundedSchedule.fits_of_bits u v
  have mem : r ∈ rows G := List.getElem_mem j.isLt
  have term {A} (z : Multiflow.AlgorithmArithmeticSparse.Vec (dim G)) (hz : ∀ i : Fin (dim G), Fits A z[i.val])
      (e : Fin (dim G) × Bool) : Fits A (scalar e.2*z[e.1.val]) := by
    simpa using Fits.product (SparseNewton.signedUnitFits e.2) (hz e.1)
  have dot {A} (z : Multiflow.AlgorithmArithmeticSparse.Vec (dim G)) (hz : ∀ i : Fin (dim G), Fits A z[i.val])
      (ys : Terms (dim G)) (within : ys.Sublist r.terms) : Fits (3*(A+1)) (rowDot ys z) := by
    have len := within.length_le.trans (row_width G r mem)
    have sum := Fits.listSum ys (fun e => scalar e.2*z[e.1.val]) A (fun e _ => term z hz e)
    exact sum.widen (by simpa only [Nat.mul_comm 3] using Nat.mul_le_mul_left (A+1) len)
  have sx : Fits (3*(H+1)+6) s := SparseNewton.slackFits G x H hx r mem
  have dt := dot d hd r.terms (List.Sublist.refl _)
  have quotient1 := Fits.quotient dt sx
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have rem : Fits (0+(3*(K+1)+(3*(H+1)+6))+1) (1-rowDot r.terms d/s) := by
    simpa only [sub_eq_add_neg] using Fits.addends one (Fits.opposite quotient1)
  have quotient2 := Fits.quotient rem sx
  have scale := RoundedPriceCertificate.finalScale_fits G B
  have twice := Fits.product two scale
  have mass := Fits.quotient quotient2 twice
  refine ⟨fun e _ => ⟨(term x hx e).widen (by change H≤W; omega),(term d hd e).widen (by omega)⟩,
    fun ys sub => ⟨(dot x hx ys sub).widen (by change 3*(H+1)≤W; omega),(dot d hd ys sub).widen (by omega)⟩,
    (SparseNewton.rhsFits G r mem).widen (by omega),sx.widen (by omega),quotient1.widen (by omega),
    rem.widen (by omega),quotient2.widen (by omega),scale.widen (by omega),twice.widen (by omega),
    mass.widen (by omega),?_⟩
  change (BoundedMultipliers.weights G x q t)[j] = _
  exact BoundedMultipliers.weights_get x q t j

/-- Registers in the bounded price query actually issued at this round, down
to the Hessian products and each comparison made when quantizing an arc. -/
structure QueryRegisters (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (W : ℕ) : Prop where
  newton : ∀ {x q}, NewtonCall b x q → NewtonRegisters G x q W
  multipliers : ∀ j, MultiplierRegisters hn hm b j W
  mass : ∀ j : Fin (rows G).length, Fits W (RoundedPriceCertificate.solve hn hm b).mass[j]
  arc : ∀ (i : Coordinate n m) (e : Fin G.nE), Fits W
    (netTable G (RoundedGridReply.weights hn hm b)).value[(number i).val][e.val]
  arcPrefix : ∀ t (i : Coordinate n m) (e : Fin G.nE),
    let w := RoundedGridReply.weights hn hm b
    let xs := (SparseNewton.RowDual.weightedNames G w).take t
    let tab := Vector.replicate (k n m) (Vector.replicate G.nE (0:ℚ))
    Fits W (SparseNewton.RowDual.accumulate G xs tab).value[(number i).val][e.val]
  quantize : ∀ (i : Coordinate n m) (e : Fin G.nE),
    let K := GridArcs.denominator G
    let d := (K*(BoundedQuery.upper b+1)).log2+1
    let x := (netTable G (RoundedGridReply.weights hn hm b)).value[(number i).val][e.val]
    if x<0 then RoundedGridReply.FloorTrace W d ((K:ℚ)*(-x))
    else RoundedGridReply.FloorTrace W d ((K:ℚ)*x)

private theorem query_registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (a : ProjectionExecution.Visit G) {W : ℕ} (cap : oracleWidth G≤W) :
    QueryRegisters hn hm (queryAt c a.rays) W := by
  have h := at_projected_query hn hm c a.rays a.dimension
  have ub := upper_le _ (queryAt_legal c a.rays a.dimension)
  refine ⟨fun call => newton_registers (h.newton call) cap,fun j => read_multiplier hn hm _ h (by omega) j cap,
    ?_,?_,?_,?_⟩
  · intro j
    exact (h.mass j).widen (by dsimp only [oracleWidth] at cap; omega)
  · intro i e
    exact (h.arc i e).widen (by dsimp only [oracleWidth] at cap; omega)
  · intro t i e
    exact (projected_arc_prefix hn hm c a.rays a.dimension t i e).widen
      (by dsimp only [oracleWidth] at cap; omega)
  · intro i e
    have q := projected_quantization_trace hn hm c a.rays a.dimension i e
    dsimp only at q ⊢
    split <;> rename_i hsign
    · simp only [if_pos hsign] at q; exact floor_widen (by dsimp only [oracleWidth] at cap; omega) _ _ q
    · simp only [if_neg hsign] at q; exact floor_widen (by dsimp only [oracleWidth] at cap; omega) _ _ q

/-- Arithmetic at an actual round of the outer search, on one common bound.
This covers rebuilding and applying the projection, forming the next query,
the partial loads and weights of the returned path/slack list. -/
structure RoundRegisters (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (a : ProjectionExecution.Visit G) (W : ℕ) : Prop where
  rebuild : ConstructionBounds a.rays W
  projection : ApplicationBounds (frame a.rays).1 (fun e => (c e : ℚ)) W
  direction : DirectionRegisters W (RawPriceProjection.direction c a.rays)
  query : QueryRegisters hn hm (queryAt c a.rays) W
  loads : let p := RoundedGridReply.reply hn hm (queryAt c a.rays)
          ∀ part, part.Sublist p.paths → ∀ e, Fits W (RawPaths.loadUnits part e : ℚ)
  weights : let b := queryAt c a.rays
            let p := RoundedGridReply.reply hn hm b
            ∀ z ∈ pool b p.den p.paths, Fits W z.2

private theorem round_registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    {L W : ℕ} (a : ProjectionExecution.Visit G) (h : RoundBounds hn hm c a L)
    (le : width G L a.rays.length≤W) : RoundRegisters hn hm c a W := by
  obtain ⟨load,wt⟩ := h.scan
  have hd := direction_widen _ h.direction le
  dsimp only [width] at le
  exact ⟨build_widen _ h.rebuild (by omega),apply_widen _ _ h.project (by omega),hd,
    query_registers hn hm c a (by omega),
    fun p hp e => (load p hp e).widen (by omega),fun z hz => (wt z hz).widen (by omega)⟩

/-- Both capacity branches use the same constants. Each list of ray sets is
the list passed to the actual outer search, including its terminating call. -/
theorem outer_search_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      (∀ a ∈ sites hn hm c, RoundRegisters hn hm c a W) ∧
      (∀ a ∈ sites hn hm d, RoundRegisters hn hm d a W) := by
  obtain ⟨C,k,bound⟩ := width_polynomial
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  let L := prec c
  have first (e : Fin G.nE) : c e ≤ 2^(Finset.univ.sup c).size :=
    (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  have second (e : Fin G.nE) : StrongSparseSpectrum.doubledTable (G:=G) c e ≤ 2^L := by
    dsimp only [L,prec]
    rw [StrongSparseSpectrum.doubledTable_eq,pow_succ]
    change 2*c e ≤ _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right 2 (first e)
  have run (v : Fin G.nE → ℕ) (hv : ∀ e, v e ≤ 2^L) (a : ProjectionExecution.Visit G)
      (ha : a ∈ sites hn hm v) : RoundRegisters hn hm v a (C*(InputPolynomial.input G c)^k) :=
    round_registers hn hm v a (reached_round hn hm v L (by unfold L prec; omega) hv a ha)
      (bound ⟨n,m,G,c,a.rays.length,a.dimension⟩)
  exact ⟨run c (fun e => (first e).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))),run _ second⟩

end Multiflow.DoubleClique.ProjectionInputBits
