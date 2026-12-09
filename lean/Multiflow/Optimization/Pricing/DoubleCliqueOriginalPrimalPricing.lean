import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
import Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridExactFlow

/-! Original-capacity pricing with the signed terminal support retained.
Whenever its coefficients are nonnegative, that very execution also yields
a rational physical optimum. An amplified grid call and support reduction recover a feasible basis on
the remaining sign patterns. The pricing estimate includes the dyadic
threshold arithmetic, residual updates, and heavy-ray scans. -/
namespace Multiflow.DoubleClique.OriginalPrimalPricing

open Island CapacityRays RawStepWork TightBasisSolve
open OptimizedPricing
variable {n m : ℕ} {G : Network n m}

structure Output (c : Fin G.nE → ℕ) (f : Pinned G) where
  rays : List (Ray G)
  size : rays.length ≤ G.nE
  tight : ∀ r ∈ rays, r.Tight (lengthOf (G:=G) f.val)
  solution : Solution rays c

theorem Output.optimal {c : Fin G.nE → ℕ} {f : Pinned G} (out : Output c f) :
    (rationalStock out.solution.pool).length ≤ G.nE ∧ Optimal G c (stock out.solution.pool) ∧
    value (stock out.solution.pool) = dualCost G c (lengthOf (G:=G) f.val) := by
  obtain ⟨num,rest⟩ := out.solution.physical _ (pinned_admissible f.val f.property) out.tight
  exact ⟨num.trans out.size,rest⟩

def oracle (hn : 0<n) (hm : 0<m) : MeteredOracle G (PhysicalPricing.allowance G) :=
  fun b _ =>
    let a := GridPricing.solve hn hm b
    (a.assembled.reply, GridExactFlow.pricingCharge a)

def prices (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  RawStepWork.solve c _ (oracle hn hm)

theorem prices_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let p := prices hn hm c
    let s := 1+G.nV+G.nE
    p.oracleOps+p.projectionOps+p.stepOps ≤ 9000000788*s^4*(1+Nat.clog 2 s)^4 := by
  let p := prices hn hm c
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have es : G.nE+1 ≤ s := by dsimp [s]; omega
  have calls : p.calls ≤ s := p.calls_le.trans es
  have spend := p.oracle_le (9000000256*s^3*L^4) (fun b hb => GridPricing.full_work hn hm b hb)
  have q := spend.trans (Nat.mul_le_mul_right _ calls)
  have proj := p.projection_le.trans (Nat.mul_le_mul calls (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left es 3)))
  have steps := RawStepWork.solve_step_bound c (oracle hn hm)
  have one : 1 ≤ L := by dsimp [L]; omega
  have one4 := Nat.pow_le_pow_right one (show 1 ≤ 4 by decide)
  have p0 : 32*s^4 ≤ 32*s^4*L^4 := Nat.le_mul_of_pos_right _ (pow_pos one 4)
  have p1 : 500*s^4*L ≤ 500*s^4*L^4 := Nat.mul_le_mul_left _ (by simpa using one4)
  change p.stepOps ≤ 500*s^4*L at steps
  change p.oracleOps+p.projectionOps+p.stepOps ≤ 9000000788*s^4*L^4
  nlinarith only [q,proj,p0,p1,steps]

private def ofRows (c : Fin G.nE → ℕ) (f : Pinned G) (rows : Pool G)
    (size : rows.length ≤ G.nE) (tight : ∀ z ∈ rows, z.1.Tight (lengthOf (G:=G) f.val))
    (nn : ∀ z ∈ rows, 0 ≤ z.2) (rep : ∀ e, represented rows e = c e) : Output c f := by
  let rays := rows.map Prod.fst
  let idx : Fin rays.length ≃ Fin rows.length := finCongr (List.length_map ..)
  have get (i : Fin rays.length) : rays.get i = (rows.get (idx i)).1 := by
    simp [rays,idx,List.get_eq_getElem]
  let a := Vector.ofFn (fun i : Fin rays.length => (rows.get (idx i)).2)
  refine ⟨rays,by simpa [rays] using size,fun r h => ?_,a,?_,?_⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact tight z hz
  · intro i
    change 0 ≤ (Vector.ofFn _)[i]
    simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using nn _ (List.get_mem rows (idx i))
  · intro e
    simp only [combination,a,Fin.getElem_fin,Vector.getElem_ofFn,get,RawPriceProgress.column]
    rw [← rep e]
    refine (idx.sum_comp (fun j => (rows.get j).2 * ((rows.get j).1.column e : ℚ))).trans ?_
    unfold represented
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl

/-- Read the signs of the retained coefficients. Success costs at most one
comparison per physical row, with no new LP call or system solve. -/
def fast {c : Fin G.nE → ℕ} (f : Pinned G) (best : f ∈ minimizers G c)
    (t : TerminalSupport c) : Option (Output c f) :=
  if nn : ∀ z ∈ t.rows, 0 ≤ z.2 then
    some (ofRows c f t.rows t.length_le (t.tight f best) nn (fun e => (t.coeff e).symm))
  else none

theorem fast_success_iff {c : Fin G.nE → ℕ} (f : Pinned G) (best : f ∈ minimizers G c)
    (t : TerminalSupport c) :
    (fast f best t).isSome = true ↔ ∀ z ∈ t.rows, 0 ≤ z.2 := by
  unfold fast
  split <;> simp_all

private def positiveRows (rows : Pool G) := rows.filter (fun z => decide (0 < z.2))

private theorem positive_rep (rows : Pool G) (nn : ∀ z ∈ rows, 0 ≤ z.2) (e : Fin G.nE) :
    represented (positiveRows rows) e = represented rows e := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    have tail := ih (fun t h => nn t (List.mem_cons_of_mem _ h))
    by_cases h : 0 < z.2
    · simpa only [positiveRows,List.filter_cons_of_pos,decide_eq_true h,represented,
        List.map_cons,List.sum_cons,add_right_inj] using tail
    · have zero := le_antisymm (le_of_not_gt h) (nn z List.mem_cons_self)
      simpa [positiveRows,represented,h,zero] using tail

/-- Convert the amplified grid result to a tight basis for the selected
original label. Zero coefficients can lie off this label's tight face. -/
private def fromGrid (c : Fin G.nE → ℕ) (f : Pinned G)
    (best : f ∈ minimizers G c) (g : GridExactFlow.Report G c) : Output c f := by
  let rows := positiveRows g.pool
  have pos (z) (hz : z ∈ rows) := of_decide_eq_true (List.mem_filter.mp hz).2
  exact ofRows c f rows ((List.length_filter_le ..).trans g.row_bound)
    (fun z h => g.positive_tight f best z (List.mem_filter.mp h).1 (pos z h))
    (fun z h => (pos z h).le) (fun e => (positive_rep g.pool g.nonnegative e).trans (g.represented e))

private def finish (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (p : Report c _ (oracle hn hm) G.nE) : Output c p.label.val × ℕ :=
  match fast p.label.val p.label.property p.terminal with
  | some out => (out,0)
  | none =>
    let g := GridExactFlow.solve hn hm c
    (fromGrid c p.label.val p.label.property g,g.pricingOps+g.prepOps+g.pivotOps)

structure Result (c : Fin G.nE → ℕ) where
  label : Pinned G
  best : label ∈ minimizers G c
  output : Output c label
  rankOps : ℕ
  amplifiedOps : ℕ
  readOps : ℕ

def Result.ops {c : Fin G.nE → ℕ} (r : Result c) := r.rankOps+r.amplifiedOps+r.readOps

/-- The label and basis are shared with the reported execution. The final
quadratic allowance covers sign and zero scans and reading the two lists of
length at most E into the physical ray and coefficient tables. -/
def solveReport (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Result c :=
  let p := prices hn hm c
  let r := finish hn hm c p
  ⟨p.label.val,p.label.property,r.1,p.oracleOps+p.projectionOps+p.stepOps,r.2,32*(G.nE+1)^2⟩

theorem amplified_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let g := GridExactFlow.solve hn hm c
    (solveReport hn hm c).amplifiedOps ≤ g.pricingOps+g.prepOps+g.pivotOps := by
  let p := prices hn hm c
  change (finish hn hm c p).2 ≤ _
  unfold finish
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem amplified_zero (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nn : ∀ z ∈ (prices hn hm c).terminal.rows, 0 ≤ z.2) :
    (solveReport hn hm c).amplifiedOps = 0 := by
  let p := prices hn hm c
  have h : (fast p.label.val p.label.property p.terminal).isSome = true :=
    (fast_success_iff ..).mpr nn
  change (finish hn hm c p).2 = 0
  unfold finish
  split <;> simp_all

def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) := (solveReport hn hm c).output

/-- The serialized answer uses both sides of this same execution. -/
def solveLabeled (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Σ f : Pinned G, Output c f :=
  let r := solveReport hn hm c
  ⟨r.label,r.output⟩

theorem solve_optimal (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := solve hn hm c
    (rationalStock out.solution.pool).length ≤ G.nE ∧ Optimal G c (stock out.solution.pool) ∧
      value (stock out.solution.pool) = dualCost G c (lengthOf (G:=G) (prices hn hm c).label.val.val) :=
  (solve hn hm c).optimal

end Multiflow.DoubleClique.OriginalPrimalPricing
