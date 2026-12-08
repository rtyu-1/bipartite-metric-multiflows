import Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReply
import Multiflow.Optimization.Rounding.DoubleCliqueRowArcs
import Multiflow.Existence.Reassembly.DoubleCliqueLeakProjection
import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalQueryBudget

/-! Original physical paths from the bounded sparse LP. The edge and vertex
box penalties in the exact row dual pay for the losses from ending a path at
an artificial terminal and trimming overload on original edges. -/
namespace Multiflow.DoubleClique.OptimizedPricing.PhysicalPricing
open SparseNewton SparseNewton.Barrier SparseNewton.RowDual
open Island.EdgePriceQuery BoundedReply
variable {n m : ℕ} {G : Network n m}

/-- Allow one path per augmented edge per coordinate, and one slack ray per
original edge in the subsequent rank search. -/
def allowance (G : Network n m) := k n m * (G.nE+G.nV) + G.nE

private def joinAxes (xs : Coordinate n m → Rows G) : Rows G :=
  (List.ofFn fun i : Fin (k n m) => xs (number.symm i)).flatten

private theorem joined {α : Type*} [AddCommMonoid α]
    (xs : Coordinate n m → Rows G) (f : Route G × ℚ → α) :
    ((joinAxes xs).map f).sum = ∑ i, ((xs i).map f).sum := by
  have flatten (ls : List (Rows G)) :
      (ls.flatten.map f).sum = (ls.map (fun r => (r.map f).sum)).sum := by
    induction ls with
    | nil => simp
    | cons a ls ih => simp [ih,Function.comp_def]
  unfold joinAxes
  rw [flatten,List.map_ofFn,Fin.sum_ofFn]
  exact (number.symm).sum_comp (fun i => ((xs i).map f).sum)

private theorem joined_size (xs : Coordinate n m → Rows G)
    (small : ∀ i, (xs i).length ≤ G.nE+G.nV) :
    (joinAxes xs).length + G.nE ≤ allowance G := by
  unfold joinAxes allowance
  rw [List.length_flatten,List.map_ofFn,Fin.sum_ofFn]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin (k n m), (G.nE+G.nV) := Finset.sum_le_sum (fun i _ => small _)
    _ = _ := by simp

private theorem joined_nonneg (xs : Coordinate n m → Rows G)
    (nn : ∀ i, ∀ z ∈ xs i, 0 ≤ z.2) : ∀ z ∈ joinAxes xs, 0 ≤ z.2 := by
  intro z hz
  obtain ⟨rs,hr,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  exact nn _ _ hz

/-- Once the coordinate paths are projected, all costs of discarded end
segments and all overload trims fit within the explicit row-dual penalties. -/
private def combine (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (out : BoundedMultipliers.Report G) (computed : out = BoundedMultipliers.solve hn hm b)
    (xs : Coordinate n m → Rows G)
    (small : ∀ i, (xs i).length ≤ G.nE+G.nV) (nn : ∀ i, ∀ z ∈ xs i, 0 ≤ z.2)
    (loads : ∀ e, ∑ i, physicalLoad (xs i) e ≤ arcLoad G (fun j => out.mass[j]) e)
    (gain : (∑ j, boundary G (kind G j)*out.mass[j]) ≤
      (∑ i, physicalReward (xs i)) +
      ∑ i, ∑ v, if fixed G v then 0 else |RowDual.imbalance G (fun j => out.mass[j]) i v|) :
    RawPriceLoop.Reply G b (allowance G) := by
  let w := fun j : RowIndex G => out.mass[j]
  have spec := BoundedMultipliers.solve_spec hn hm b
  rw [←computed] at spec
  obtain ⟨_,nonneg,station,gap⟩ := spec
  let u := fun e => max 0 (arcLoad G w e - b e)
  apply assemble b (joinAxes xs) out.label _ (joined_nonneg xs nn) (joined_size xs small)
    u (fun e => le_max_left ..)
  · intro e
    unfold physicalLoad
    rw [joined]
    have h := loads e
    change _ ≤ arcLoad G w e at h
    have hu : arcLoad G w e - b e ≤ u e := le_max_right ..
    change (∑ i, physicalLoad (xs i) e) ≤ (b e : ℚ) + u e
    linarith only [h,hu]
  · change (Island.EdgePriceQuery.bill b out.label : ℚ) < 2*rowValue G w + 1 at gap
    have obj := physical_objective_of_stationary G b w station
    have over := total_overload G b w nonneg station
    have leak := total_ordinary_imbalance G b w nonneg station
    have edge := mass_nonneg G w nonneg (highLength G)
    have vert := mass_nonneg G w nonneg (potentialBox G)
    change ∑ e, u e ≤ _ at over
    change _ ≤ (∑ i, physicalReward (xs i)) +
      ∑ i, ∑ v, if fixed G v then 0 else |RowDual.imbalance G w i v| at gain
    change (∑ j, boundary G (kind G j)*w j) ≤ _ at gain
    have grouped : physicalReward (joinAxes xs) = ∑ i, physicalReward (xs i) := joined xs _
    rw [grouped]
    linarith only [gap,obj,over,leak,gain,edge,vert]

private theorem axis_gain (w : RowIndex G → ℚ) (f : Coordinate n m → Fin G.nE → ℚ)
    (eq : ∀ i, f i = net G w i) (i : Coordinate n m) :
    (∑ e, (terminalPotential (G:=G) i (G.edge e).2 - terminalPotential (G:=G) i (G.edge e).1)
      * net G w i e) ≤ physicalReward (LeakProjection.axisRows G (f i)) +
      ∑ v, if fixed G v then 0 else |RowDual.imbalance G w i v| := by
  rw [eq i]
  have h := LeakProjection.axisRows_payoff G (net G w i) i
  have dv (v) : LeakDecomposition.imbalance G (net G w i) v = -RowDual.imbalance G w i v :=
    net_leak G w i v
  simpa only [dv,abs_neg] using h

private theorem projected (w : RowIndex G → ℚ) (nn : ∀ j, 0 ≤ w j)
    (f : Coordinate n m → Fin G.nE → ℚ) (eq : ∀ i, f i = net G w i) :
    let xs := fun i => LeakProjection.axisRows G (f i)
    (∀ i, (xs i).length ≤ G.nE+G.nV) ∧ (∀ i, ∀ z ∈ xs i, 0 ≤ z.2) ∧
    (∀ e, ∑ i, physicalLoad (xs i) e ≤ arcLoad G w e) ∧
    (∑ j, boundary G (kind G j)*w j) ≤ (∑ i, physicalReward (xs i)) +
      ∑ i, ∑ v, if fixed G v then 0 else |RowDual.imbalance G w i v| := by
  refine ⟨fun i => LeakProjection.axisRows_count G (f i),
    fun i => LeakProjection.axisRows_nonneg G (f i),?_,?_⟩
  · intro e
    refine le_trans ?_ (net_load G w nn e)
    apply Finset.sum_le_sum
    intro i _
    change physicalLoad (LeakProjection.axisRows G (f i)) e ≤ _
    rw [eq i]
    exact LeakProjection.axisRows_load G (net G w i) e
  · rw [←net_objective, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => axis_gain w f eq i)

private def axisTable (f : Coordinate n m → Fin G.nE → ℚ) :=
  Vector.ofFn fun j : Fin (k n m) => LeakProjection.axisReport G (f (number.symm j))

private theorem axisTable_rows (f : Coordinate n m → Fin G.nE → ℚ) (i : Coordinate n m) :
    ((axisTable f)[(number i).val]).1 = LeakProjection.axisRows G (f i) := by
  simp only [axisTable,Vector.getElem_ofFn,LeakProjection.axisReport_rows]
  change LeakProjection.axisRows G (f (number.symm (number i))) = _
  rw [Equiv.symm_apply_apply]

private def searchSum (tab : Vector (Rows G × ℕ) (k n m)) : ℕ :=
  (List.ofFn (fun i : Fin (k n m) => tab[i.val].2)).sum

private theorem searchSum_bound (f : Coordinate n m → Fin G.nE → ℚ) :
    searchSum (axisTable f) ≤ k n m * (16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) := by
  unfold searchSum axisTable
  simp only [Vector.getElem_ofFn,Fin.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin (k n m), (16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) :=
      Finset.sum_le_sum (fun i _ => LeakProjection.axisReport_search G (f (number.symm i)))
    _ = _ := by simp

/-- The three counters record the bounded LP, its row-to-edge table, and
the augmented-support searches that produce the physical paths. -/
structure ReplyReport (G : Network n m) (b : Fin G.nE → ℕ) where
  value : RawPriceLoop.Reply G b (allowance G)
  lpOps : ℕ
  tableOps : ℕ
  searchOps : ℕ

/-- Produce both sides of a strict subunit doubled gap on the original graph.
Each coordinate search produces its physical rows and its count in one pass.
The table retains both when the coordinates are joined into a bounded reply. -/
def replyReport (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : ReplyReport G b :=
  let run := BoundedMultipliers.solveReport hn hm b
  let w := fun j : RowIndex G => run.value.mass[j]
  let table := netTable G w
  let f := fun (i : Coordinate n m) (e : Fin G.nE) => table.value[(number i).val][e.val]
  let axes := axisTable f
  let xs := fun (i : Coordinate n m) => axes[(number i).val].1
  have eq (i) : f i = net G w i := funext (netTable_get G w i)
  have ok := projected w (BoundedMultipliers.solve_spec hn hm b).2.1 f eq
  have rows : xs = fun i => LeakProjection.axisRows G (f i) := funext (axisTable_rows f)
  let ans := combine hn hm b run.value rfl xs (rows ▸ ok.1) (rows ▸ ok.2.1)
    (rows ▸ ok.2.2.1) (rows ▸ ok.2.2.2)
  ⟨ans, run.ops, table.ops, searchSum axes⟩

def reply (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) : RawPriceLoop.Reply G b (allowance G) :=
  (replyReport hn hm b).value

/-- Per actual bounded answer, condition the LP charge on the allowed input
magnitude. Edge scatter and all physical support searches are graph-bounded. -/
theorem replyReport_bounds (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (allowance G)) :
    let r := replyReport hn hm b
    r.lpOps ≤ OriginalQueryBudget.multiplierAllowance G ∧
    r.tableOps ≤ 100*QueryBudget.graphSize G ∧
    r.searchOps ≤ k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) :=
  ⟨OriginalQueryBudget.multiplier_query hn hm b legal, netTable_bound G _, searchSum_bound _⟩

private theorem reply_sound (b : Fin G.nE → ℕ) (a : RawPriceLoop.Reply G b (allowance G)) :
    a.label ∈ Island.minimizers G b ∧ a.paths.length ≤ k n m*(G.nE+G.nV) ∧
    Feasible G b (GeneratorAssembly.interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(RawPaths.rewardUnits a.paths : ℚ)/a.den + 1 :=
  ⟨a.minimizes,Nat.le_of_add_le_add_right a.count,a.valid,a.gap⟩

theorem reply_spec (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let a := reply hn hm b
    a.label ∈ Island.minimizers G b ∧ a.paths.length ≤ k n m*(G.nE+G.nV) ∧
    Feasible G b (GeneratorAssembly.interpret a.den a.paths) ∧
    (bill b a.label : ℚ) < 2*(RawPaths.rewardUnits a.paths : ℚ)/a.den + 1 :=
  reply_sound b (reply hn hm b)

/-- An original-price driver for arbitrary nonnegative integer capacities.
All bounded subqueries, including the last zero projection, compute physical
path and label certificates from their own input capacities. -/
def original (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawPriceProjection.solveMeasured c (allowance G) (fun b _ => reply hn hm b)

theorem original_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    out.1.val ∈ Island.minimizers G c ∧
    out.2.1 ≤ G.nE+1 ∧ out.2.2 ≤ 32*(G.nE+1)^4 :=
  ⟨(original hn hm c).1.property,
    RawPriceProjection.solve_calls c (allowance G) (fun b _ => reply hn hm b),
    RawPriceProjection.solve_projection_work c (allowance G) (fun b _ => reply hn hm b)⟩

/-- Charge the bounded LP and its numerical readout once per actual oracle
call of the original driver. Path decomposition is charged separately. -/
theorem original_numeric_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (original hn hm c).2.1 * OriginalQueryBudget.multiplierAllowance G ≤
      4480000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4 :=
  OriginalQueryBudget.original_calls c (RawPriceProjection.directionWithWork c)
    (fun b _ => reply hn hm b)

/-- Numerical solves and the actual projections charged together on the
original graph. Physical path extraction and ray selection have separate costs. -/
theorem original_pricing_components (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    let s := 1+G.nV+G.nE
    out.2.1 * OriginalQueryBudget.multiplierAllowance G + out.2.2 ≤
      8960000032*s^4*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := (1+Nat.clog 2 s)^4
  have degree : G.nE+1 ≤ s := by dsimp [s]; omega
  have sr : s.sqrt+1 ≤ 2*s := by have := Nat.sqrt_le_self s; dsimp [s] at *; omega
  have first := (original_numeric_work hn hm c).trans (Nat.mul_le_mul_right L
    (Nat.mul_le_mul_left (4480000000*s^3) sr))
  have four := Nat.pow_le_pow_left degree 4
  have grow : s^4 ≤ s^4*L :=
    Nat.le_mul_of_pos_right _ (by dsimp [L]; positivity)
  have proj := (original_spec hn hm c).2.2.trans (Nat.mul_le_mul_left 32 (four.trans grow))
  exact (Nat.add_le_add first proj).trans_eq (by dsimp only [s,L]; ring)

/-- Uniform allowance for one scatter of the LP row weights and all coordinate
support searches on this physical graph. -/
def extractionAllowance (G : Network n m) :=
  100*QueryBudget.graphSize G + k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2)

theorem replyReport_component_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (allowance G)) :
    let r := replyReport hn hm b
    r.lpOps + (r.tableOps + r.searchOps) ≤
      OriginalQueryBudget.multiplierAllowance G + extractionAllowance G := by
  obtain ⟨lp,tab,search⟩ := replyReport_bounds hn hm b legal
  exact Nat.add_le_add lp (Nat.add_le_add tab search)

private theorem extraction_bound (G : Network n m) :
    let s := 1+G.nV+G.nE
    extractionAllowance G ≤ 1000*s^3*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have sz : 1 ≤ s := by dsimp [s]; omega
  have sites := QueryBudget.terminal_count G
  have lg (u : ℕ) (le : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right le).trans (Nat.log_le_clog 2 s)
  have kn : 1+k n m ≤ 4*L := by
    have a := lg n (by dsimp [s]; omega)
    have b := lg m (by dsimp [s]; omega)
    dsimp [k,L]; omega
  have table : 100*QueryBudget.graphSize G ≤ 100*(4*L*s) :=
    Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right s kn)
  have rest : k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) ≤ 4*L*(16*s*(3*s)^2) := by
    apply Nat.mul_le_mul (by omega)
    apply Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by dsimp [s];omega))
    exact Nat.pow_le_pow_left (by dsimp [s]; omega) _
  have grow : s ≤ s^3 := by simpa using Nat.pow_le_pow_right sz (show 1 ≤ 3 by decide)
  have normalize : 100*(4*L*s) ≤ 400*L*s^3 := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left (400*L) grow
  exact (Nat.add_le_add (table.trans normalize) rest).trans (by change _ ≤ 1000*s^3*L; nlinarith)

/-- Charge the three bounded-reply components on the actual number of calls,
plus the accumulated Gram–Schmidt work. Other path assembly and rank-search
operations are outside these counters. -/
theorem original_search_components (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    let s := 1+G.nV+G.nE
    out.2.1 * (OriginalQueryBudget.multiplierAllowance G + extractionAllowance G) + out.2.2 ≤
      8960001032*s^4*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let out := original hn hm c
  have calls : out.2.1 ≤ s := (original_spec hn hm c).2.1.trans (by dsimp [s];omega)
  have grow : L ≤ L^4 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ L by dsimp [L];omega) (show 1 ≤ 4 by decide)
  have a := Nat.mul_le_mul calls (extraction_bound G)
  change out.2.1*extractionAllowance G ≤ s*(1000*s^3*L) at a
  have b := Nat.mul_le_mul_left (1000*s^4) grow
  have total := original_pricing_components hn hm c
  change out.2.1*OriginalQueryBudget.multiplierAllowance G + out.2.2 ≤ 8960000032*s^4*L^4 at total
  change out.2.1*(OriginalQueryBudget.multiplierAllowance G + extractionAllowance G) + out.2.2 ≤ _
  change _ ≤ 8960001032*s^4*L^4
  nlinarith only [a,b,total]

end Multiflow.DoubleClique.OptimizedPricing.PhysicalPricing
