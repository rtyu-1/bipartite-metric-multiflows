import Multiflow.Model.Duality.DoubleCliquePinnedMinMax
import Multiflow.Optimization.Pricing.DoubleCliqueSparseValue
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! A complete bounded scalar and labeling query for free double-clique
multiflows. The physical graph and capacities are its only data inputs.
The LP has no target-grid assumption. The strict inequalities used in
rounding follow from its two-phase exact rational barrier run. -/
namespace Multiflow.DoubleClique.OptimizedPricing.BoundedQuery
open Island EdgePriceQuery AlgorithmArithmeticSparse SparseNewton SparseValue
open SparseNewton.Barrier.Schedule
variable {n m : ℕ} {G : Network n m}

def ratio (G : Network n m) (U : ℕ) := 256 * (1 + dim G * (2*U)^2)

private theorem objective_budget (c : Fin G.nE → ℕ) (U : ℕ) (cap : ∀ e, c e ≤ U) :
    Newton.Schedule.budget (objectiveVector G c) ≤ ratio G U := by
  apply budget_of_abs
  intro j
  obtain ⟨z,rfl⟩ := (index G).surjective j
  cases z with
  | inl e =>
    simp [objectiveVector]
    exact_mod_cast Nat.mul_le_mul_left 2 (cap e)
  | inr v => simp [objectiveVector]

/-- Execute the LP at a known capacity bound. Retain its original-edge
lengths and cache all decoded potential coordinates before thresholding. -/
def runPrices (c : Fin G.nE → ℕ) (U : ℕ) (cap : ∀ e, c e ≤ U) : Work (SparseWitness.Prices G) :=
  let run := Prepared.pricePoint G (objectiveVector G c) (ratio G U)
  have ok : Barrier.interior G run.value := by
    dsimp only [run]
    rw [Prepared.pricePoint_value]
    exact (pricePoint_gap G _ _ (objective_budget c U cap)).1
  ⟨readPrices run.value (fun r hr => (ok r hr).le), run.ops⟩

theorem runPrices_minimizes (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (U : ℕ) (cap : ∀ e, c e ≤ U) :
    ((runPrices c U cap).value.witness hn hm c) ∈ minimizers G c := by
  have cert := pricePoint_gap G _ _ (objective_budget c U cap)
  let x := (Prepared.pricePoint G (objectiveVector G c) (ratio G U)).value
  have inside : Barrier.interior G x := by simpa [x,Prepared.pricePoint_value] using cert.1
  apply read_minimizes hn hm c x (fun r hr => (inside r hr).le)
  intro w feasible
  dsimp only [x]
  rw [Prepared.pricePoint_value]
  have h := (pricePoint_gap G _ _ (objective_budget c U cap)).2 w feasible
  rw [pairing_cost, pairing_cost] at h
  linarith

/-- The maximum is zero for an edgeless graph and costs at most one
capacity comparison per physical edge. -/
def upper (c : Fin G.nE → ℕ) := Finset.univ.sup c

theorem le_upper (c : Fin G.nE → ℕ) (e : Fin G.nE) : c e ≤ upper c :=
  Finset.le_sup (Finset.mem_univ e)

theorem upper_le (c : Fin G.nE → ℕ) (U : ℕ) (cap : ∀ e, c e ≤ U) :
    upper c ≤ U := Finset.sup_le (fun e _ => cap e)

/-- Returned label tables retain the original physical vertex IDs. -/
def labels (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Pinned G :=
  (runPrices c (upper c) (le_upper c)).value.witness hn hm c

theorem labels_minimize (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    labels hn hm c ∈ minimizers G c := runPrices_minimizes hn hm c _ _

def value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) := bill c (labels hn hm c)

/-- The scalar callback required by the physical fork and edge scans is now
instantiated on every queried graph. No scalar or minimizing-label oracle
is an input to this program. -/
theorem exact_value (hn : 0<n) (hm : 0<m) : ExactValue G (value hn hm) :=
  fun c => ⟨_, labels_minimize hn hm c, rfl⟩

/-- The computed integer is twice the attained physical multiflow maximum.
The path stock here is an existence witness for the returned scalar. -/
theorem physical_optimum (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (∃ F : Stock G, Optimal G c F ∧
      (value hn hm c : ℝ) = 2 * DoubleClique.value F) ∧
    ∀ H : Stock G, Feasible G c H → 2 * DoubleClique.value H ≤ (value hn hm c : ℝ) := by
  obtain ⟨F,g,nonneg,capacity,tight⟩ :=
    pinned_minmax G hn hm (fun e => (c e : ℝ)) (fun e => Nat.cast_nonneg _)
  let f := labels hn hm c
  have feasible : Feasible G c F := ⟨nonneg,capacity⟩
  have adm := pinned_admissible f.val f.property
  change DoubleClique.value F = pinnedCost c g at tight
  have cheap : pinnedCost c f ≤ pinnedCost c g :=
    (mem_minimizers c f).mp (labels_minimize hn hm c) g
  have eqn : DoubleClique.value F = pinnedCost c f :=
    (weakDuality adm feasible).antisymm (cheap.trans_eq tight.symm)
  have answer : (value hn hm c : ℝ) = 2 * pinnedCost c f := bill_cast c f
  refine ⟨⟨F,optimal_of_dual adm feasible eqn,answer.trans (congrArg (2*·) eqn.symm)⟩,?_⟩
  intro H hH
  rw [answer]
  apply mul_le_mul_of_nonneg_left (weakDuality adm hH) (by norm_num)

/-- A conservative scalar-operation report for the value entry. Compiled
rows are shared by the two LP phases. The additional quadratic envelope
pays for building the objective, decoding coordinates, rounding and
billing the winning labels. It is an upper charge, not an exact tally. -/
def scalarReport (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Work ℕ :=
  let run := runPrices c (upper c) (le_upper c)
  let f := run.value.witness hn hm c
  ⟨bill c f, run.ops + 128*(QueryBudget.graphSize G)^2⟩

theorem scalarReport_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (scalarReport hn hm c).value = value hn hm c := rfl

/-- Recovering a single scalar uses one maximum over the edges, one
multiply per physical objective coefficient, one owner-table construction,
the explicit coordinate array, one winner scan, and one integer bill. -/
theorem readout_charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (p : SparseWitness.Prices G) :
    6*G.nE + (Prepared.ownerTable G).ops + 8*(dim G) + 8 + p.witnessOps hn hm c ≤
      128*(QueryBudget.graphSize G)^2 := by
  let D := QueryBudget.graphSize G
  have terms := QueryBudget.terminal_count G
  have v : G.nV ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have e : G.nE ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have d : dim G ≤ D := by dsimp [dim,D,QueryBudget.graphSize]; nlinarith
  have one : 1 ≤ D := by dsimp [D,QueryBudget.graphSize]; nlinarith
  have sq : D ≤ D^2 := by simpa [sq] using Nat.mul_le_mul_left D one
  have o := (Prepared.owner_table_ops G).trans (Nat.mul_le_mul v (terms.trans v))
  have w := QueryBudget.witness_bound G p hn hm c
  change _ ≤ 128*D^2
  change p.witnessOps hn hm c ≤ 80*D^2 at w
  nlinarith only [o,e,d,sq,one,w]

theorem scalarReport_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (scalarReport hn hm c).ops ≤ 4000000*(QueryBudget.graphSize G)^2*
      ((QueryBudget.graphSize G).sqrt+1) * QueryBudget.logFactor (QueryBudget.graphSize G) (upper c) := by
  let D := QueryBudget.graphSize G
  let L := QueryBudget.logFactor D (upper c)
  let p := objectiveVector G c
  let B := ratio G (upper c)
  have lp := Prepared.pricePoint_bound G p (upper c) B (Nat.le_refl _)
  change (Prepared.pricePoint G p B).ops ≤ 1300000*D^2*(D.sqrt+1)*L at lp
  have factor : D^2 ≤ D^2*(D.sqrt+1)*L :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans
      (Nat.le_mul_of_pos_right _ (show 0<L by dsimp [L,QueryBudget.logFactor]; omega))
  change (Prepared.pricePoint G p B).ops + 128*D^2 ≤ 4000000*D^2*(D.sqrt+1)*L
  nlinarith only [lp,factor]

/-- On bounded probes, include terminal-coordinate overhead in the original
physical size. The exponent of the logarithm is explicit. -/
theorem scalarReport_physical (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (cap : ∀ e, c e ≤ 4*G.nE+1) :
    let s := 1+G.nV+G.nE
    (scalarReport hn hm c).ops ≤ 1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  have h := Nat.mul_le_mul_left 4000000 (QueryBudget.physical_shape G (upper_le c _ cap))
  dsimp only at h ⊢
  exact (scalarReport_bound hn hm c).trans (by
    simpa only [← Nat.mul_assoc] using h)


def scan (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :=
  BatchPriceQuery.scan (labels hn hm) c U

theorem scan_correct (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nE)) (live : ∀ e ∈ U, 0<c e) :
    (scan hn hm c U).1 = BatchPriceQuery.support c U ∧
      (scan hn hm c U).2 ≤ (BatchPriceQuery.support c U).card+1 :=
  BatchPriceQuery.scan_correct _ (exact_value hn hm) _ (labels_minimize hn hm) c U live

end Multiflow.DoubleClique.OptimizedPricing.BoundedQuery
