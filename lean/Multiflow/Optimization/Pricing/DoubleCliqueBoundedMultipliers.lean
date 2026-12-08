import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

/-! Read the row dual of the same bounded LP invocation as the physical
labeling. Rows are indexed by occurrence, so parallel edges and repeated
rows have separate weights. The normalization uses the original capacities. -/
namespace Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers

open Multiflow.AlgorithmArithmeticSparse
open SparseNewton SparseNewton.Barrier SparseNewton.Barrier.Schedule SparseValue
open Island Island.EdgePriceQuery
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private gradientStep rootFrom rootFrom_spec logCost logCost_value logFrom_ops
  hot_ratio step_nat from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

variable {n m : ℕ} {G : Network n m}

private def finalScale (r B : ℕ) : ℚ :=
  let t₀ := 1/(B:ℚ)
  Newton.Schedule.factor .grow r ^ Newton.Schedule.steps r (4*((r:ℚ)+1)/t₀) * t₀

private theorem last_state (G : Network n m) (p : Vec (dim G)) (B : ℕ)
    (bound : Newton.Schedule.budget p ≤ B) :
    let x := (Prepared.pricePoint G p B).value
    let r := (rows G).length
    let t := finalScale r B
    4*((r:ℚ)+1) ≤ t ∧ Centered G (x,Newton.scale t p) := by
  let t₀ : ℚ := 1/(B:ℚ)
  let r := (rows G).length
  let a := Newton.Schedule.factor .grow r
  let i := Newton.Schedule.steps r (4*((r:ℚ)+1)/t₀)
  let s := ((startTarget G p B).value,Newton.scale t₀ p)
  have pos : 0 < t₀ := one_div_pos.mpr ((Newton.Schedule.budget_pos p).trans_le bound)
  have h := run_centered G .grow s (initialize_centered G p B bound) i
  have eq : (run G a s i).value.2 = Newton.scale (finalScale r B) p :=
    (run_objective G a s i).trans (Newton.Schedule.scale_scale _ _ _)
  refine ⟨(div_le_iff₀ pos).mp (Newton.Schedule.target_grow r _),?_⟩
  dsimp only
  rw [Prepared.pricePoint_value]
  change Centered G ((run G a s i).value.1,Newton.scale (finalScale r B) p)
  rw [←eq]
  exact h

/-- Read every row once after the last Newton direction has been computed. -/
private def weights (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    Vector ℚ (rows G).length :=
  let cs := (Prepared.compile G).value
  let d := (gradientStep cs x q).value
  let vals := cs.map fun r =>
    let s := slack r x
    (1-rowDot r.terms d/s)/s/(2*t)
  ⟨vals.toArray,by simp [vals,cs,Prepared.compile_rows]⟩

private theorem weights_get (x q : Vec (dim G)) (t : ℚ) (j : RowIndex G) :
    (weights G x q t)[j] = multiplier G x q j / (2*t) := by
  simp only [weights,Prepared.compile_rows,Fin.getElem_fin,Vector.getElem_mk,
    List.getElem_toArray,List.getElem_map]
  rfl

structure Report (G : Network n m) where
  label : Pinned G
  mass : Vector ℚ (rows G).length

/-- The two outputs share the computed LP point. A single additional
Newton direction suffices for the entire row-multiplier table. -/
private def originalSolve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Report G :=
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let x := (Prepared.pricePoint G p B).value
  have inter : interior G x :=
    (last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))).2.1
  let t := finalScale (rows G).length B
  ⟨(readPrices x (fun r hr => (inter r hr).le)).witness hn hm c,
    weights G x (Newton.scale t p) t⟩

/-- The physical label and the dual of the sparse row system are both
computed. Their objectives differ by less than half a doubled unit. -/
private theorem originalSpec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := originalSolve hn hm c
    let w := fun j : RowIndex G => out.mass[j]
    out.label = BoundedQuery.labels hn hm c ∧
    (∀ j, 0 ≤ w j) ∧
    (∀ z, ∑ j, rowDot (row G j).terms z * w j = cost c z) ∧
    (bill c out.label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1/2 := by
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let x := (Prepared.pricePoint G p B).value
  let r := (rows G).length
  let t := finalScale r B
  let q := Newton.scale t p
  have ⟨large, inter, central⟩ := last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))
  change 4*((r:ℚ)+1) ≤ t at large
  change interior G x at inter
  change energy G x (direction G x q).value ≤ 1/64 at central
  have pos : 0<t := by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have cert := gap_certificate G inter q (δ:=1/8) (by norm_num) (by norm_num)
    (by norm_num; exact central)
  have eqn (z) : pairing z q = t * (2*cost c z) := by
    change pairing z (Newton.scale t p) = _
    unfold pairing Newton.scale
    simp only [Vector.getElem_ofFn]
    rw [←pairing_cost]
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let w := fun j : RowIndex G => (originalSolve hn hm c).mass[j]
  have weight (j : RowIndex G) : w j = multiplier G x q j / (2*t) :=
    weights_get x q t j
  have divide (f : RowIndex G → ℚ) :
      ∑ j, f j * w j = (∑ j, f j * multiplier G x q j)/(2*t) := by
    simp_rw [weight, ←mul_div_assoc]
    rw [Finset.sum_div]
  refine ⟨rfl,?_,?_,?_⟩
  · intro j
    change 0 ≤ w j
    rw [weight]
    exact div_nonneg (cert.1 _) (by positivity)
  · intro z
    change (∑ j, rowDot (row G j).terms z * w j) = _
    rw [divide,←stationarity G inter q z,eqn,div_eq_iff (by positivity)]
    ring
  · let prices := readPrices x (fun r hr => (inter r hr).le)
    have billBound := prices.bill_witness_le hn hm c
    change (bill c (originalSolve hn hm c).label : ℝ) ≤
      2 * ∑ e, (length G x e : ℝ) * (c e : ℝ) at billBound
    have b : (bill c (originalSolve hn hm c).label : ℚ) ≤ 2*cost c x := by
      unfold SparseValue.cost
      exact_mod_cast billBound
    have gap := cert.2.2
    rw [eqn] at gap
    change t*(2*cost c x) - dualValue G x q ≤ (1+1/8)*(r:ℚ) at gap
    change (bill c (originalSolve hn hm c).label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1/2
    rw [divide]
    change _ < 2*(dualValue G x q/(2*t))+1/2
    have cancel : 2*(dualValue G x q/(2*t)) = dualValue G x q/t := by field_simp; ring
    rw [cancel,add_comm,←sub_lt_iff_lt_add',lt_div_iff₀ pos]
    nlinarith only [large,gap,mul_le_mul_of_nonneg_right b pos.le,Nat.cast_nonneg (α:=ℚ) r]

/-- Tail recursion for the last barrier scale. Each pass is one rational
multiplication, independent of the bit lengths of the intermediate values. -/
private def powerLoop (a : ℚ) : ℕ → ℚ → ℚ
  | 0, t => t
  | j+1, t => powerLoop a j (a*t)

private def multiplyScale (a : ℚ) (j : ℕ) (t : ℚ) : Work ℚ := ⟨powerLoop a j t,j⟩

private theorem multiplyScale_spec (a : ℚ) (j : ℕ) (t : ℚ) :
    (multiplyScale a j t).value = a^j*t ∧ (multiplyScale a j t).ops = j := by
  refine ⟨?_,rfl⟩
  change powerLoop a j t = _
  induction j generalizing t with
  | zero => simp [powerLoop]
  | succ j ih => simp [powerLoop,ih,pow_succ,mul_assoc]

/-- Compute the ceiling logarithm and square root for the growth plan with
the same counted bounded-integer routines as the LP driver. -/
def scaleWork (r B : ℕ) : Work ℚ :=
  let rt := rootFrom r r
  let width := 100*(rt.value+1)
  let log := logCost (4*(r+1)*B)
  let steps := width*log.value
  let a : ℚ := 1+1/(width:ℚ)
  let product := multiplyScale a steps (1/(B:ℚ))
  ⟨product.value,rt.ops+log.ops+product.ops+12⟩

private theorem scaleWork_value (r B : ℕ) : (scaleWork r B).value = finalScale r B := by
  rw [scaleWork,finalScale]
  simp only [multiplyScale_spec,hot_ratio,step_nat,logCost_value,(rootFrom_spec r r).1,
    min_eq_left (Nat.sqrt_le_self _)]
  rfl

theorem scaleWork_ops (r B : ℕ) :
    (scaleWork r B).ops ≤ 14+3*r+4*Newton.Schedule.steps r (4*((r:ℚ)+1)/(1/(B:ℚ))) := by
  have rt := (rootFrom_spec r r).2
  have lg : (logCost (4*(r+1)*B)).ops = 1+3*Nat.clog 2 (4*(r+1)*B) := by
    rw [←logCost_value]; exact logFrom_ops _ 1 _
  simp only [scaleWork,lg,(rootFrom_spec r r).1,min_eq_left (Nat.sqrt_le_self _),
    (multiplyScale_spec ..).2,logCost_value,hot_ratio,step_nat,Newton.Schedule.block]
  have fit := Nat.le_mul_of_pos_left (Nat.clog 2 (4*(r+1)*B)) (by omega :
    0 < 100*(r.sqrt+1))
  omega

/-- Meter the extra sparse Newton solve and the two sparse scalar products
for each row. The common 2t is formed once. A row of width b costs 4b+5
for its two dot products, slack subtraction, and multiplier formula. -/
def weightsWork (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    Work (Vector ℚ (rows G).length) :=
  let compiled := Prepared.compile G
  let cs := compiled.value
  let delta := gradientStep cs x q
  let den := 2*t
  let values := cs.map fun r =>
    let s := slack r x
    (1-rowDot r.terms delta.value/s)/s/den
  let rowOps := (cs.map fun r => 4*r.terms.length+5).sum
  ⟨⟨values.toArray,by simp [values,cs,compiled,Prepared.compile_rows]⟩,
    compiled.ops+delta.ops+1+rowOps⟩

private theorem weightsWork_value (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    (weightsWork G x q t).value = weights G x q t := rfl

theorem weightsWork_ops (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    (weightsWork G x q t).ops = (Prepared.compile G).ops +
      (Barrier.direction G x q).ops + 1 +
      ((rows G).map fun r => 4*r.terms.length+5).sum := by
  simp only [weightsWork,Prepared.compile_rows]
  rfl

/-- Compute the point once. Both the label and all normalized row
multipliers read that same point. The scalar readout allowance also pays
for constructing the objective, ratio and physical coordinate tables. -/
def solveReport (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Work (Report G) :=
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let run := Prepared.pricePoint G p B
  have inter : interior G run.value :=
    (last_state G p B (objective_budget c _ (BoundedQuery.le_upper c))).2.1
  let r := k n m*(2*G.nE)+2*dim G
  let scale := scaleWork r B
  let z := weightsWork G run.value (Newton.scale scale.value p) scale.value
  ⟨⟨(readPrices run.value (fun a ha => (inter a ha).le)).witness hn hm c,z.value⟩,
    run.ops + 128*(QueryBudget.graphSize G)^2 + scale.ops + dim G + z.ops + 6⟩

private theorem solveReport_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (solveReport hn hm c).value = originalSolve hn hm c := by
  simp only [solveReport,originalSolve,←row_count,scaleWork_value,weightsWork_value]

def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Report G :=
  (solveReport hn hm c).value

theorem solve_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := solve hn hm c
    let w := fun j : RowIndex G => out.mass[j]
    out.label = BoundedQuery.labels hn hm c ∧
    (∀ j, 0 ≤ w j) ∧
    (∀ z, ∑ j, rowDot (row G j).terms z * w j = cost c z) ∧
    (bill c out.label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1 := by
  simp only [solve,solveReport_value]
  obtain ⟨same,nn,station,gap⟩ := originalSpec hn hm c
  exact ⟨same,nn,station,by linarith only [gap]⟩

/-- At the unchanged final iterate the billed label is within half a
doubled unit of the normalized dual objective. -/
theorem solve_half_gap (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := solve hn hm c
    let w := fun j : RowIndex G => out.mass[j]
    (bill c out.label : ℚ) < 2*(∑ j, (row G j).rhs * w j)+1/2 := by
  simp only [solve,solveReport_value]
  exact (originalSpec hn hm c).2.2.2

end Multiflow.DoubleClique.OptimizedPricing.BoundedMultipliers
