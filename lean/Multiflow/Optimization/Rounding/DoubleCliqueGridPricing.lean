import Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing
import Multiflow.Optimization.SupportReduction.DoubleCliqueRowRange
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridArcs
import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork
import Multiflow.Optimization.Rounding.DoubleCliqueGridQuantWork
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueIntegerReply

/-! Reserve a fixed part of the bounded LP's additive gap for rounding
coordinate arc flows to a single graph-sized integer denominator. -/
namespace Multiflow.DoubleClique.OptimizedPricing.GridPricing
open SparseNewton RowDual Barrier Island Island.EdgePriceQuery GeneratorAssembly RawPaths

variable {n m : ℕ} {G : Network n m}

/-- Each omitted ordinary endpoint has unit cost; each discarded unit of a
physical route costs at most two. Both losses are allowed in ordinary units.
The scale reserve covers the terminal payoff and divergence changes caused
by rounding the physical arc table. -/
private theorem rounding_budget {label lower terminal reward leak roundedLeak u edges vertices δ : ℚ}
    (gap : label < 2*lower+1/2) (identity : lower = terminal-8*edges-4*vertices)
    (edges0 : 0≤edges) (vertices0 : 0≤vertices)
    (over : u ≤ edges) (leaks : leak ≤ vertices)
    (roundLeak : roundedLeak ≤ leak+δ) (primal : terminal ≤ reward+roundedLeak+δ)
    (reserve : 4*δ ≤ 1/2) : label+4*u < 2*reward+1 := by
  linarith only [gap,identity,edges0,vertices0,over,leaks,roundLeak,primal,reserve]

private def excess (b : Fin G.nE → ℕ) (w : RowIndex G → ℚ) (e : Fin G.nE) :=
  max 0 (arcLoad G w e-b e)

private theorem projected_gain (J : Coordinate n m → Fin G.nE → ℤ) {K : ℕ} (pos : 0<K)
    (xs : Coordinate n m → Counts G) (eq : ∀ i, xs i = GridProjection.axisRows G (J i)) :
    let y := fun i e => (J i e : ℚ)/K
    GridArcs.objective G y ≤ (∑ i, (rewardUnits (xs i) : ℚ)/K) + GridArcs.ordinary G y := by
  dsimp only
  unfold GridArcs.objective GridArcs.ordinary
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [eq i]
  exact (GridProjection.axisRows_spec G (J i) i K pos).2.2.2

private theorem grid_budget (b : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0≤w j) (station : IsStationary G b w) (label : Pinned G)
    (gap : (bill b label : ℚ) < 2*rowValue G w+1/2) {U : ℕ}
    (cap : ∀ i e, |net G w i e| ≤ U+1) (J : Coordinate n m → Fin G.nE → ℤ)
    (eq : (fun i e => (J i e : ℚ)/GridArcs.denominator G) =
      GridArcs.grid G (GridArcs.denominator G) U (net G w))
    (xs : Coordinate n m → Counts G) (hx : ∀ i, xs i = GridProjection.axisRows G (J i)) :
    let K := GridArcs.denominator G
    (∀ i, (xs i).length ≤ G.nE+G.nV) ∧
    (∀ e, (∑ i, (loadUnits (xs i) e : ℚ)/K) ≤ b e + excess b w e) ∧
    (bill b label : ℚ) + 4*∑ e, excess b w e < 2*(∑ i, (rewardUnits (xs i) : ℚ)/K)+1 := by
  let K := GridArcs.denominator G
  let z := net G w
  let y := GridArcs.grid G K U z
  have pos := GridArcs.denominator_pos G
  refine ⟨fun i => (hx i).symm ▸ GridProjection.axisRows_length G (J i),?_,?_⟩
  · intro e
    have before := (GridArcs.load_le G K U z pos cap e).trans (net_load G w nn e)
    have one (i) : (loadUnits (xs i) e : ℚ)/K ≤ |y i e| := by
      rw [hx i, ← show (J i e : ℚ)/K = y i e from congrFun (congrFun eq i) e]
      exact (GridProjection.axisRows_spec G (J i) i K pos).2.2.1 e
    exact ((Finset.sum_le_sum (fun i _ => one i)).trans before).trans (by
      have h : arcLoad G w e - b e ≤ excess b w e := le_max_right ..
      linarith only [h])
  · have div (i v) : LeakDecomposition.imbalance G (z i) v = -RowDual.imbalance G w i v :=
      net_leak G w i v
    have ord : GridArcs.ordinary G z ≤ mass G w (potentialBox G) := by
      simpa only [GridArcs.ordinary,div,abs_neg] using
        (show (∑ i, ∑ v, if fixed G v then 0 else |LeakDecomposition.imbalance G (z i) v|) ≤ _ from by
          simp only [div,abs_neg]
          exact total_ordinary_imbalance G b w nn station)
    have obj : rowValue G w = GridArcs.objective G z - 8*mass G w (highLength G) -
        4*mass G w (potentialBox G) := by
      rw [GridArcs.objective,net_objective]
      exact physical_objective_of_stationary G b w station
    have path := projected_gain J pos xs hx
    dsimp only at path
    rw [eq] at path
    have orig := GridArcs.objective_loss G K U z pos cap
    have dev := GridArcs.ordinary_loss G K U z pos cap
    have reserve := GridArcs.doubled_loss_lt_half G
    have margin : 4*(2*(k n m : ℚ)*G.nE/K) ≤ 1/2 := by
      change 2*(2*(k n m : ℚ)*G.nE/K+2*(k n m : ℚ)*G.nE/K) < 1/2 at reserve
      linarith only [reserve]
    apply rounding_budget gap obj (mass_nonneg G w nn _) (mass_nonneg G w nn _)
      (total_overload G b w nn station) ord dev _ margin
    exact orig.trans (add_le_add_right path _)

/-- A fixed-denominator physical reply with the operation reports emitted
by the LP, row scan, grid comparisons, support searches and physical trim. -/
structure Report (G : Network n m) (b : Fin G.nE → ℕ) where
  assembled : IntegerReply.Report G b (PhysicalPricing.allowance G)
  denominator_eq : assembled.reply.den = GridArcs.denominator G
  assembly_bound : assembled.ops ≤ G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV))
  lpOps : ℕ
  tableOps : ℕ
  gridComparisons : ℕ
  supportOps : ℕ
  gridOps : ℕ
  peelOps : ℕ
  auxOps : ℕ

def quantizedTable (G : Network n m) (K U : ℕ) (arc : NetTable G) :=
  GridQuantWork.build G K U (fun i e => arc[number i][e])

def integerTable (G : Network n m) (K U : ℕ) (arc : NetTable G) :=
  (quantizedTable G K U arc).values

theorem integerTable_get (G : Network n m) (K U : ℕ) (arc : NetTable G)
    (i : Fin (k n m)) (e : Fin G.nE) :
    (integerTable G K U arc)[i][e] = GridArcs.quantize K U arc[i][e] := by
  simpa only [Equiv.apply_symm_apply] using
    GridQuantWork.get G K U (fun j e => arc[number j][e]) i e

private def numerator (t : Vector (Vector (ℤ × ℕ) G.nE) (k n m))
    (i : Coordinate n m) (e : Fin G.nE) := (t[number i][e]).1

private theorem grid_eq (K U : ℕ) (w : RowIndex G → ℚ) :
    let t := integerTable G K U (netTable G w).value
    (fun i e => (numerator t i e : ℚ)/K) = GridArcs.grid G K U (net G w) := by
  funext i e
  simp only [numerator,integerTable_get,GridArcs.grid,GridArcs.rounded]
  exact congrArg (fun q => ((GridArcs.quantize K U q).1 : ℚ)/K) (netTable_get G w i e)

def axisTable (G : Network n m) (J : Coordinate n m → Fin G.nE → ℤ) :=
  Vector.ofFn fun i : Fin (k n m) => GridProjection.axisReport G (J (number.symm i))

private theorem axisTable_get (J : Coordinate n m → Fin G.nE → ℤ) (i : Coordinate n m) :
    ((axisTable G J)[number i]).1 = GridProjection.axisRows G (J i) := by
  simp only [axisTable,Fin.getElem_fin,Vector.getElem_ofFn]
  change (GridProjection.axisReport G (J (number.symm (number i)))).1 = _
  rw [Equiv.symm_apply_apply]
  exact (GridProjection.axisReport_spec G (J i)).1

def completeAxes (G : Network n m) (J : Coordinate n m → Fin G.nE → ℤ) :=
  Vector.ofFn fun i : Fin (k n m) => GridPeelWork.fullAxis G (J (number.symm i))

theorem complete_get (J : Coordinate n m → Fin G.nE → ℤ) (i : Fin (k n m)) :
    (completeAxes G J)[i] = GridPeelWork.fullAxis G (J (number.symm i)) :=
  Vector.getElem_ofFn i.isLt

/-- Store the integer numerators and every projected axis once. No clearing
of rational denominators is used by this path-construction program. -/
def solve (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : Report G b := by
  let run := BoundedMultipliers.solveReport hn hm b
  let out := run.value
  let w := fun j : RowIndex G => out.mass[j]
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let arc := netTable G w
  let quant := quantizedTable G K U arc.value
  let tab := quant.values
  let J := numerator tab
  let paths := completeAxes G J
  let xs := fun i : Coordinate n m => (paths[number i]).1.1
  have matchRows (i) : xs i = GridProjection.axisRows G (J i) := by
    change (completeAxes G J)[number i].1.1 = _
    rw [complete_get,Equiv.symm_apply_apply]
    exact (GridPeelWork.axisReport_spec G (J i)).1
  have matchGrid : (fun i e => (J i e : ℚ)/K) = GridArcs.grid G K U (net G w) := grid_eq K U w
  have cap (i e) : |net G w i e| ≤ (U:ℚ)+1 :=
    (solve_net_bound hn hm b i e).trans (add_le_add_right (by exact_mod_cast BoundedQuery.le_upper b e) 1)
  have cert := BoundedMultipliers.solve_spec hn hm b
  have charges := grid_budget b w cert.2.1 cert.2.2.1 out.label
    (BoundedMultipliers.solve_half_gap hn hm b) cap J matchGrid xs matchRows
  have small := charges.1
  have over := charges.2.1
  have budget := charges.2.2
  let nn := fun e => show 0 ≤ excess b w e from le_max_left ..
  let ans := IntegerReply.fromAxes number.symm xs K (GridArcs.denominator_pos G)
    b out.label small (excess b w) nn over budget
  have same := (IntegerReply.fromAxes_cost number.symm xs K (GridArcs.denominator_pos G)
    b out.label small (excess b w) nn over budget)
  exact ⟨ans,same.1,same.2,run.ops,arc.ops,∑ i : Fin (k n m), ∑ e : Fin G.nE, (tab[i][e]).2,
    ∑ i : Fin (k n m), (paths[i]).1.2.1, quant.ops, ∑ i : Fin (k n m), (paths[i]).1.2.2,
    ∑ i : Fin (k n m), (paths[i]).2⟩

def reply (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    RawPriceLoop.Reply G b (PhysicalPricing.allowance G) := (solve hn hm b).assembled.reply

private theorem fixed_spec (b : Fin G.nE → ℕ) (x : Report G b) :
    let a := x.assembled.reply
    a.den = GridArcs.denominator G ∧ a.paths.length ≤ k n m*(G.nE+G.nV) ∧
    a.label ∈ minimizers G b ∧ Feasible G b (interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(rewardUnits a.paths : ℚ)/a.den+1 :=
  ⟨x.denominator_eq,Nat.le_of_add_le_add_right x.assembled.reply.count,
    x.assembled.reply.minimizes,x.assembled.reply.valid,x.assembled.reply.gap⟩

/-- The near-optimal original paths always have the same graph-size
denominator, even when the rational Newton iterates have large denominators. -/
theorem reply_spec (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let a := reply hn hm b
    a.den = GridArcs.denominator G ∧ a.paths.length ≤ k n m*(G.nE+G.nV) ∧
    a.label ∈ minimizers G b ∧ Feasible G b (interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(rewardUnits a.paths : ℚ)/a.den+1 := fixed_spec b (solve hn hm b)

def original (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawPriceProjection.solveMeasured c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b)

theorem original_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    out.1.val ∈ minimizers G c ∧ out.2.1 ≤ G.nE+1 ∧ out.2.2 ≤ 32*(G.nE+1)^4 :=
  ⟨(original hn hm c).1.property,
    RawPriceProjection.solve_calls c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b),
    RawPriceProjection.solve_projection_work c (PhysicalPricing.allowance G) (fun b _ => reply hn hm b)⟩

end Multiflow.DoubleClique.OptimizedPricing.GridPricing
