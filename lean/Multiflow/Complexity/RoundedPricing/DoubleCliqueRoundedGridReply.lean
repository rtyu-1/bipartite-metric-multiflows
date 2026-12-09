import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridExtractionCharge
import Multiflow.Complexity.Pricing.DoubleCliqueMeasuredProjection
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Project the rounded solver's row masses to integer coordinate flow tables,
decompose them into paths, and trim overloads on the original physical edges. -/

namespace Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply
open SparseNewton SparseNewton.RowDual SparseNewton.Barrier Island Island.EdgePriceQuery
open GeneratorAssembly RawPaths
open private Multiflow.DoubleClique.OptimizedPricing.GridPricing.grid_budget
  Multiflow.DoubleClique.OptimizedPricing.GridPricing.excess
  Multiflow.DoubleClique.OptimizedPricing.GridPricing.numerator
  Multiflow.DoubleClique.OptimizedPricing.GridPricing.grid_eq from Multiflow.Optimization.Rounding.DoubleCliqueGridPricing

variable {n m : ℕ} {G : Network n m}

abbrev weights (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (j : RowIndex G) : ℚ :=
  (RoundedPriceCertificate.solve hn hm b).mass[j]

/-- The strict half-unit gap leaves less than one twenty-fourth of excess
mass on an upper edge-length box. This is sufficient to range-bound the
physical signed flow fed to grid quantization. -/
theorem net_bound (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (i : Coordinate n m)
    (e : Fin G.nE) : |net G (weights hn hm b) i e| ≤ (b e : ℚ)+1 := by
  let w := weights hn hm b
  let label := (RoundedPriceCertificate.solve hn hm b).label
  obtain ⟨_,nn,station,gap⟩ := RoundedPriceCertificate.solve_spec hn hm b
  change ∀ j, 0 ≤ w j at nn
  change IsStationary G b w at station
  change (bill b label : ℚ) < 2*rowValue G w + 1/2 at gap
  have box := upper_mass_le hn b w nn station label
  have small : mass G w (highLength G) < 1/24 := by linarith only [box,gap]
  have one : mass G w (atUpper (index G (.inl e))) ≤ mass G w (highLength G) := by
    rw [←total_length_boxes]
    exact Finset.single_le_sum (f:=fun a => mass G w (atUpper (index G (.inl a))))
      (fun a _ => mass_nonneg G w nn _) (Finset.mem_univ e)
  have part : |net G w i e| ≤ ∑ a, |net G w a e| :=
    Finset.single_le_sum (fun a _ => abs_nonneg (net G w a e)) (Finset.mem_univ i)
  change |net G w i e| ≤ _
  linarith only [net_load G w nn e,arcLoad_le G b w nn station e,one,small,part]

open private join join_spec from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueIntegerReply

/-- Integer path counts produced by all coordinates, in the order in which
the capacity sweep reads them. -/
def axisInput (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : Counts G :=
  let tab := GridPricing.integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (weights hn hm b)).value
  let paths := GridPricing.completeAxes G (Multiflow.DoubleClique.OptimizedPricing.GridPricing.numerator tab)
  (IntegerReply.axisList number.symm (fun i : Coordinate n m => (paths[number i]).1.1)).flatten

private abbrev certificatePair (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :=
  (RoundedPriceCertificate.solve hn hm b, (RoundedPriceCertificate.measuredSolve hn hm b).ops)

private def measuredPair (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :=
  let run := RoundedPriceCertificate.measuredSolve hn hm b
  (run.value, run.ops)

@[csimp] private theorem certificatePair_eq : @certificatePair = @measuredPair := by
  funext n m G hn hm b
  exact Prod.ext (RoundedPriceCertificate.measuredSolve_value hn hm b).symm rfl

/-- Operations after the signed arc table has been quantized. The coordinates now
carry integer counts. Each is peeled separately, and the concatenated path
table is trimmed against the integer capacities in the same grid units. -/
def integerExtractionOps (G : Network n m) (b : Fin G.nE → ℕ) (K : ℕ)
    (tab : Vector (Vector (ℤ × ℕ) G.nE) (k n m)) : ℕ :=
  let paths := GridPricing.completeAxes G (Multiflow.DoubleClique.OptimizedPricing.GridPricing.numerator tab)
  let xs := fun i : Coordinate n m => (paths[number i]).1.1
  let joined := join (IntegerReply.axisList number.symm xs)
  let caps := Vector.ofFn fun e => K*b e
  let trim := CapacityTrim.trimCounted (fun e : Fin G.nE => caps[e.val]) joined.1
  GridExtractionCharge.axes G paths + (G.nE + joined.2 + trim.2)

/-- The same integer table and per-coordinate peeling used by the released
grid constructor now take their input from the actual rounded certificate. -/
structure Extraction (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) where
  answer : RawPriceLoop.Reply G b (PhysicalPricing.allowance G)
  ops : ℕ
  certificateOps : ℕ
  certificate_eq : certificateOps = (RoundedPriceCertificate.measuredSolve hn hm b).ops
  work : ops ≤ GridExtractionCharge.allowance G
    ((GridArcs.denominator G * (BoundedQuery.upper b+1)).log2+1)
  den_eq : answer.den = GridArcs.denominator G
  paths_eq : answer.paths =
    (CapacityTrim.trimCounted (fun e => GridArcs.denominator G*b e) (axisInput hn hm b)).1
  label_eq : answer.label = (RoundedPriceCertificate.solve hn hm b).label
  ops_eq :
    let K := GridArcs.denominator G
    let arc := netTable G (weights hn hm b)
    let quant := GridPricing.quantizedTable G K (BoundedQuery.upper b) arc.value
    ops = arc.ops + quant.ops + integerExtractionOps G b K quant.values

/-- The integer paths and their extraction charge share the same stored arc,
quantization, coordinate and assembly reports. -/
opaque extraction (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : Extraction hn hm b := by
  let pair := certificatePair hn hm b
  let report := pair.1
  let w := fun j : RowIndex G => report.mass[j]
  let label := report.label
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let arc := netTable G w
  let quant := GridPricing.quantizedTable G K U arc.value
  let tab := quant.values
  let J := Multiflow.DoubleClique.OptimizedPricing.GridPricing.numerator tab
  let paths := GridPricing.completeAxes G J
  let xs := fun i : Coordinate n m => (paths[number i]).1.1
  have matchRows (i) : xs i = GridProjection.axisRows G (J i) := by
    change (GridPricing.completeAxes G J)[number i].1.1 = _
    rw [GridPricing.complete_get,Equiv.symm_apply_apply]
    exact (GridPeelWork.axisReport_spec G (J i)).1
  have matchGrid : (fun i e => (J i e : ℚ)/K) = GridArcs.grid G K U (net G w) := Multiflow.DoubleClique.OptimizedPricing.GridPricing.grid_eq K U w
  have cap (i e) : |net G w i e| ≤ (U:ℚ)+1 :=
    (net_bound hn hm b i e).trans (add_le_add_right (by exact_mod_cast BoundedQuery.le_upper b e) 1)
  obtain ⟨_,nn,station,gap⟩ := RoundedPriceCertificate.solve_spec hn hm b
  have h := Multiflow.DoubleClique.OptimizedPricing.GridPricing.grid_budget b w nn station label gap cap J matchGrid xs matchRows
  let δ := Multiflow.DoubleClique.OptimizedPricing.GridPricing.excess b w
  have δnn : ∀ e, 0 ≤ δ e := fun e => le_max_left ..
  let ans := IntegerReply.fromAxes number.symm xs K (GridArcs.denominator_pos G)
    b label h.1 δ δnn h.2.1 h.2.2
  have eqn := IntegerReply.fromAxes_cost number.symm xs K (GridArcs.denominator_pos G)
    b label h.1 δ δnn h.2.1 h.2.2
  refine ⟨ans.reply,arc.ops + quant.ops + GridExtractionCharge.axes G paths + ans.ops, pair.2,rfl,
    GridExtractionCharge.bound b w ans.ops eqn.2,eqn.1,?_,rfl,?_⟩
  · let axes := IntegerReply.axisList number.symm xs
    change (CapacityTrim.trimCounted (fun e : Fin G.nE => (Vector.ofFn (fun j => K*b j))[e.val])
      (join axes).1).1 = _
    have eq : (fun e : Fin G.nE => (Vector.ofFn (fun j => K*b j))[e.val]) = (fun e => K*b e) := by
      funext e; exact Vector.getElem_ofFn e.isLt
    rw [eq,(join_spec axes).1]
    rfl
  · change arc.ops + quant.ops + GridExtractionCharge.axes G paths + ans.ops =
      arc.ops + quant.ops + (GridExtractionCharge.axes G paths + ans.ops)
    exact Nat.add_assoc _ _ _

/-- Expose the original fixed-denominator interface to the checked grid reply. -/
@[irreducible] def assemble (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    {a : RawPriceLoop.Reply G b (PhysicalPricing.allowance G) //
       a.den = GridArcs.denominator G} :=
  let result := extraction hn hm b
  ⟨result.answer,result.den_eq⟩

def reply (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    RawPriceLoop.Reply G b (PhysicalPricing.allowance G) := (assemble hn hm b).val

theorem reply_paths (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (reply hn hm b).paths =
      (CapacityTrim.trimCounted (fun e => GridArcs.denominator G*b e) (axisInput hn hm b)).1 := by
  unfold reply assemble
  exact (extraction hn hm b).paths_eq

/-- The grid reply preserves the label decoded from the rounded Newton point. -/
theorem reply_label (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (reply hn hm b).label = (RoundedPriceCertificate.solve hn hm b).label := by
  unfold reply assemble
  exact (extraction hn hm b).label_eq

private theorem reply_sound (b : Fin G.nE → ℕ) (a : RawPriceLoop.Reply G b (PhysicalPricing.allowance G))
    (eqn : a.den = GridArcs.denominator G) :
    a.label ∈ Island.minimizers G b ∧ a.den = GridArcs.denominator G ∧
    a.paths.length ≤ k n m * (G.nE + G.nV) ∧ Feasible G b (interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(rewardUnits a.paths : ℚ)/a.den + 1 :=
  ⟨a.minimizes,eqn,Nat.le_of_add_le_add_right a.count,a.valid,a.gap⟩

/-- Primal feasibility holds for the original capacities. The label is
optimal and the normalized path reward is within half a unit of its value. -/
theorem reply_spec (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let a := reply hn hm b
    a.label ∈ Island.minimizers G b ∧ a.den = GridArcs.denominator G ∧
    a.paths.length ≤ k n m * (G.nE + G.nV) ∧ Feasible G b (interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(rewardUnits a.paths : ℚ)/a.den + 1 :=
  reply_sound b (reply hn hm b) (assemble hn hm b).property

/-- The physical answer and both operation counts are read from one extraction. -/
def meteredOracle (hn : 0<n) (hm : 0<m) : RawStepWork.MeteredOracle G (PhysicalPricing.allowance G) :=
  fun b _ =>
    let run := extraction hn hm b
    (run.answer,run.certificateOps+run.ops)

def measuredOriginal (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawStepWork.solve c (PhysicalPricing.allowance G) (meteredOracle hn hm)

private def measuredView (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  let r := measuredOriginal hn hm c
  (r.label,r.calls,r.projectionOps)

private abbrev originalView (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawPriceProjection.solveMeasured c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b)

/-- Retain the logical call sequence and public projection counts, and compile
the view from the single driver that meters query construction, heavy-column
selection and the complete rounded oracle. -/
@[csimp] private theorem originalView_eq : @originalView = @measuredView := by
  funext n m G hn hm c
  have oracle : MeasuredProjection.forget (meteredOracle (G:=G) hn hm) = fun b _ => reply hn hm b := by
    funext b legal
    unfold MeasuredProjection.forget meteredOracle reply assemble
    rfl
  have same := MeasuredProjection.solve_eq c (meteredOracle hn hm)
  rw [oracle] at same
  exact same.symm

def original (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) := originalView hn hm c

theorem measured_view (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let r := measuredOriginal hn hm c
    (r.label,r.calls,r.projectionOps) = original hn hm c := by
  change measuredView hn hm c = originalView hn hm c
  rw [originalView_eq]

theorem original_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    out.1.val ∈ Island.minimizers G c ∧ out.2.1 ≤ G.nE+1 ∧
    out.2.2 ≤ 32*(G.nE+1)^4 :=
  ⟨(original hn hm c).1.property,
    RawPriceProjection.solve_calls c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b),
    RawPriceProjection.solve_projection_work c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b)⟩

open Multiflow.AlgorithmArithmeticCG (Fits)
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.entry
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.orientation from Multiflow.Optimization.Rounding.DoubleCliqueRowArcs
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

def arcBits (G : Network n m) (b : Fin G.nE → ℕ) :=
  (RoundedPriceCertificate.massBits G (BoundedQuery.ratio G (BoundedQuery.upper b))
    ((2*BoundedQuery.upper b).size+1) + 1) * (rows G).length

private theorem entry_fits {z : ℚ} {L : ℕ} (h : Fits L z)
    (i : Coordinate n m) (e : Fin G.nE) (a : Kind G) :
    Fits L (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.entry G i e z a) := by
  have zero : Fits L 0 := (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
  cases a <;> simp only [Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.entry]
  · split <;> try exact zero
    split <;> try exact zero
    unfold Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.orientation
    split
    · simpa using zero
    · split
      · simpa using h
      · simpa using Fits.opposite h
  all_goals exact zero

/-- A signed physical arc entry from the stored row masses. The sum runs
over row occurrences and accounts for their rational denominators. -/
theorem stored_arc_fits (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    Fits (arcBits G b) (netTable G (weights hn hm b)).value[(number i).val][e.val] := by
  rw [netTable_get]
  exact Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun j =>
    entry_fits (RoundedPriceCertificate.mass_fits hn hm b j) i e (kind G j))

/-- The integer physically stored by quantization has at most the bit
lengths of the chosen denominator and the capacity bound combined. -/
theorem quantized_arc_bits (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    let t := GridPricing.integerTable G K U (netTable G (weights hn hm b)).value
    (t[number i][e]).1.natAbs.size ≤ K.size+(U+1).size := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let x := net G (weights hn hm b) i e
  have cap : |x| ≤ (U:ℚ)+1 :=
    (net_bound hn hm b i e).trans (add_le_add_right (by exact_mod_cast BoundedQuery.le_upper b e) 1)
  have pos : 0<(K:ℚ) := by exact_mod_cast GridArcs.denominator_pos G
  have close := (GridArcs.quantize_spec K U x (GridArcs.denominator_pos G) cap).1.trans cap
  simp only [GridArcs.rounded,abs_div,abs_of_pos pos] at close
  have bound := (div_le_iff₀ pos).mp close
  have cast : (((GridArcs.quantize K U x).1.natAbs : ℕ):ℚ) ≤ (↑(K*(U+1)) : ℚ) := by
    simpa [Int.cast_natAbs, mul_comm] using bound
  have h : (GridArcs.quantize K U x).1.natAbs ≤ K*(U+1) := by exact_mod_cast cast
  dsimp only
  rw [GridPricing.integerTable_get]
  change (GridArcs.quantize K U (netTable G (weights hn hm b)).value[(number i).val][e.val]).1.natAbs.size ≤ _
  rw [netTable_get]
  apply Nat.size_le.mpr
  exact h.trans_lt ((Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self K) (Nat.lt_size_self (U+1))).trans_eq (pow_add _ _ _).symm)


open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames_eq
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate_spec from Multiflow.Optimization.Rounding.DoubleCliqueRowArcs

/-- Every cell of the actual scatter table after processing any prefix of
the multiplier list satisfies the same bound as its final value. -/
theorem arc_prefix_fits (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) (t : ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    let w := weights hn hm b
    let xs := (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames G w).take t
    let tab := Vector.replicate (k n m) (Vector.replicate G.nE (0:ℚ))
    Fits (arcBits G b) (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate
      G xs tab).value[(number i).val][e.val] := by
  let w := weights hn hm b
  let L := RoundedPriceCertificate.massBits G (BoundedQuery.ratio G (BoundedQuery.upper b))
    ((2*BoundedQuery.upper b).size+1)
  dsimp only
  rw [(Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.accumulate_spec G _ _).1,
    Vector.getElem_replicate,Vector.getElem_replicate,zero_add,
    Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.weightedNames_eq]
  let xs := (List.ofFn fun j : RowIndex G => (kind G j, w j)).take t
  have each (a : Kind G × ℚ) (ha : a ∈ xs) :
      Fits L (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual.entry G i e a.2 a.1) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha)
    exact entry_fits (RoundedPriceCertificate.mass_fits hn hm b j) i e (kind G j)
  apply (Fits.listSum xs _ L each).widen
  apply Nat.mul_le_mul_left
  simp [xs]

/-- These are the rational arguments and comparison thresholds in the
recursive calls of the integer search used by GridArcs.quantize. -/
def FloorTrace (B : ℕ) : ℕ → ℚ → Prop
  | 0, x => Fits B x ∧ RawPriceProgress.floorBits 0 x = (0,0)
  | k+1, x =>
    let mid : ℕ := 2^k
    Fits B x ∧ Fits B (mid : ℚ) ∧
      if (mid : ℚ) ≤ x then
        let next := RawPriceProgress.floorBits k (x - mid)
        RawPriceProgress.floorBits (k+1) x = (mid + next.1, 1 + next.2) ∧
          FloorTrace B k (x - mid)
      else
        let next := RawPriceProgress.floorBits k x
        RawPriceProgress.floorBits (k+1) x = (next.1, 1 + next.2) ∧ FloorTrace B k x

private theorem nat_fits (a L : ℕ) (h : a ≤ 2^L) : Fits L (a : ℚ) := by
  constructor
  · simpa using (show (a : ℤ) ≤ (2:ℤ)^L by exact_mod_cast h)
  · simpa using (Nat.one_le_two_pow (n:=L))

private theorem floor_trace {L B : ℕ} (k : ℕ) {x : ℚ} (hx : Fits L x)
    (width : L + k*(k+1) ≤ B) : FloorTrace B k x := by
  induction k generalizing x L with
  | zero => exact ⟨hx.widen (by simpa using width), rfl⟩
  | succ k ih =>
    have mid := nat_fits (2^k) k (le_refl _)
    have step : L+k+1+k*(k+1) ≤ B := by nlinarith only [width]
    refine ⟨hx.widen (by omega), mid.widen (by omega), ?_⟩
    split
    · rename_i take
      exact ⟨by simp only [RawPriceProgress.floorBits, if_pos take],
        ih (by simpa only [sub_eq_add_neg] using Fits.addends hx (Fits.opposite mid)) step⟩
    · rename_i skip
      exact ⟨by simp only [RawPriceProgress.floorBits, if_neg skip], ih hx (by omega)⟩

/-- Both sign branches use the bound for the stored physical entry.
Every recursive comparison and its residual rational have polynomial
encoding size even when the capacity itself is given in binary. -/
theorem quantization_trace (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (i : Coordinate n m) (e : Fin G.nE) :
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    let d := (K*(U+1)).log2+1
    let x := (netTable G (weights hn hm b)).value[(number i).val][e.val]
    let B := K.size + arcBits G b + d*(d+1)
    if x < 0 then FloorTrace B d ((K:ℚ)*(-x)) else FloorTrace B d ((K:ℚ)*x) := by
  let K := GridArcs.denominator G
  have hk := nat_fits K K.size (Nat.lt_size_self K).le
  have hx := stored_arc_fits hn hm b i e
  dsimp only
  split
  · exact floor_trace _ (Fits.product hk (Fits.opposite hx)) (le_refl _)
  · exact floor_trace _ (Fits.product hk hx) (le_refl _)


open private Multiflow.DoubleClique.PathBitSize.uses_some_edge
  Multiflow.DoubleClique.PathBitSize.row_le_loadUnits
  Multiflow.DoubleClique.PathBitSize.loadUnits_le
  Multiflow.DoubleClique.PathBitSize.reduced_le from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-- Even on this finer grid, each returned multiplicity and each reduced
rational path weight is controlled by the binary capacity of an edge it uses. -/
theorem path_weight_bits (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    {r : Route G × ℕ} (mem : r ∈ (reply hn hm b).paths) :
    let K := GridArcs.denominator G
    ∃ e, r.1.uses e ∧ r.2.size ≤ K.size + (b e).size ∧
      ((r.2:ℚ)/K).num.natAbs.size ≤ K.size + (b e).size ∧
      ((r.2:ℚ)/K).den.size ≤ K.size := by
  let K := GridArcs.denominator G
  obtain ⟨_,den,_,valid,_⟩ := reply_spec hn hm b
  rw [den] at valid
  obtain ⟨e,used⟩ := Multiflow.DoubleClique.PathBitSize.uses_some_edge r.1
  have bound := (Multiflow.DoubleClique.PathBitSize.row_le_loadUnits mem used).trans
    (Multiflow.DoubleClique.PathBitSize.loadUnits_le (GridArcs.denominator_pos G) valid e)
  have cnt : r.2.size ≤ K.size + (b e).size := Nat.size_le.mpr
    (bound.trans_lt ((Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self K)
      (Nat.lt_size_self (b e))).trans_eq (pow_add _ _ _).symm))
  obtain ⟨num,denom⟩ := Multiflow.DoubleClique.PathBitSize.reduced_le r.2 K
    (GridArcs.denominator_pos G)
  exact ⟨e,used,cnt,(Nat.size_le_size num).trans cnt,Nat.size_le_size denom⟩

end Multiflow.DoubleClique.OptimizedPricing.RoundedGridReply
