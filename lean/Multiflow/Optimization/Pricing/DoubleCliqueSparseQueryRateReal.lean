import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryRate
import Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing
import Mathlib.Topology.Instances.Real.Lemmas

/-! The arithmetic oracle returns a rational feasible point. Its additive
error is valid on the entire real sparse polytope, including its boundary. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.ValueQuery

open Multiflow.AlgorithmArithmeticSparse
variable {d n m : ℕ}

def realObjective (h : Vec d) (y : Fin d → ℝ) : ℝ :=
  ∑ i, y i * (h[i.val] : ℚ)

def realSlack (r : Constraint d) (y : Fin d → ℝ) : ℝ :=
  (r.terms.map fun e => ((scalar e.2 : ℚ) : ℝ)*y e.1).sum - (r.rhs : ℝ)

private def embed (x : Vec d) : Fin d → ℝ := fun i => (x[i.val] : ℚ)

private theorem objective_embed (h x : Vec d) :
    realObjective h (embed x) = (pairing x h : ℝ) := by
  simp [realObjective,pairing,embed]

private theorem slack_embed (r : Constraint d) (x : Vec d) :
    realSlack r (embed x) = (slack r x : ℝ) := by
  simp [realSlack,slack,rowDot,embed,List.map_map,Function.comp_def]

private noncomputable def mixed (x y : Fin d → ℝ) : Fin d → ℝ := fun i => x i/4+3*y i/4

private theorem objective_mixed (h : Vec d) (x y : Fin d → ℝ) :
    realObjective h (mixed x y) = realObjective h x/4+3*realObjective h y/4 := by
  simp only [realObjective,mixed,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem slack_mixed (r : Constraint d) (x y : Fin d → ℝ) :
    realSlack r (mixed x y) = realSlack r x/4+3*realSlack r y/4 := by
  have eqn (ts : Terms d) :
      (ts.map fun e => ((scalar e.2 : ℚ) : ℝ)*(mixed x y) e.1).sum =
      (ts.map fun e => ((scalar e.2 : ℚ) : ℝ)*x e.1).sum/4 +
        3*(ts.map fun e => ((scalar e.2 : ℚ) : ℝ)*y e.1).sum/4 := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      simp only [mixed]
      ring
  unfold realSlack
  rw [eqn]
  ring

private theorem continuous_slack (r : Constraint d) : Continuous (realSlack r) := by
  have h (ts : Terms d) :
      Continuous (fun y : Fin d → ℝ => (ts.map fun e => ((scalar e.2 : ℚ) : ℝ)*y e.1).sum) := by
    induction ts with
    | nil => simpa using (continuous_const : Continuous (fun _ : Fin d → ℝ => (0:ℝ)))
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (continuous_const.mul (continuous_apply t.1)).add ih
  exact (h r.terms).sub continuous_const

/-- Every real feasible objective is at least the returned value minus ε.
The type of the real comparison point has no rationality assumption. -/
theorem solve_real_spec (G : Network n m) (h : Vec (dim G)) {ε : ℚ} (pos : 0 < ε) :
    let z := (solve G h ε).value
    Barrier.interior G z.1 ∧ z.2 = pairing z.1 h ∧
    ∀ y : Fin (dim G) → ℝ, (∀ r ∈ rows G, 0 ≤ realSlack r y) →
      (z.2 : ℝ) - realObjective h y < (ε : ℝ) := by
  obtain ⟨inter,val,half⟩ := solve_half G h pos
  refine ⟨inter,val,?_⟩
  intro y feasible
  let z := (solve G h ε).value
  let w := mixed (embed z.1) y
  by_contra! bad
  have ep : (0:ℝ) < ε := by exact_mod_cast pos
  have wrow (j : Barrier.RowIndex G) : 0 < realSlack (Barrier.row G j) w := by
    have mem : Barrier.row G j ∈ rows G := List.getElem_mem ..
    have ip := inter _ mem
    have ir : 0 < realSlack (Barrier.row G j) (embed z.1) := by rw [slack_embed]; exact_mod_cast ip
    have fy := feasible _ mem
    dsimp only [w]
    rw [slack_mixed]
    linarith
  have wx : realObjective h (embed z.1) = (z.2 : ℝ) := by rw [objective_embed,val]
  have bw : realObjective h w < (z.2:ℝ)-(ε:ℝ)/2 := by
    dsimp only [w]; rw [objective_mixed,wx]; change (ε:ℝ) ≤ (z.2:ℝ) - _ at bad
    linarith
  let S : Set (Fin (dim G) → ℝ) :=
    (⋂ j : Barrier.RowIndex G, {v | 0 < realSlack (Barrier.row G j) v}) ∩
      {v | realObjective h v < (z.2:ℝ)-(ε:ℝ)/2}
  have costC : Continuous (realObjective h) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have opened : IsOpen S := (isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (continuous_slack (Barrier.row G j))).inter (isOpen_lt costC continuous_const)
  have nw : w ∈ S := ⟨Set.mem_iInter.mpr wrow,bw⟩
  have dense : DenseRange (fun v : Fin (dim G) → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨v,hv⟩ := dense.exists_mem_open opened ⟨w,nw⟩
  have vr := hv.1
  have vc := hv.2
  let q : Vec (dim G) := Vector.ofFn v
  have same : (fun i => ((v i : ℚ) : ℝ)) = embed q := by ext i; simp [embed,q]
  rw [same] at vr vc
  have qr (r : Constraint (dim G)) (mem : r ∈ rows G) : 0 ≤ slack r q := by
    obtain ⟨i,hi,eqn⟩ := List.mem_iff_getElem.mp mem
    have sj := Set.mem_iInter.mp vr (⟨i,hi⟩ : Barrier.RowIndex G)
    change 0 < realSlack (rows G)[i] (embed q) at sj
    rw [eqn,slack_embed] at sj
    exact_mod_cast sj.le
  change realObjective h (embed q) < _ at vc
  rw [objective_embed] at vc
  have rat := half q qr
  change z.2-pairing q h < ε/2 at rat
  have rr : (z.2:ℝ)-(pairing q h:ℝ) < (ε:ℝ)/2 := by exact_mod_cast rat
  linarith

/-- The sparse value query lemma, with the two arithmetic bounds for the
same real-polytope oracle and the feasible-path option on physical capacities. -/
theorem sparse_value_queries (G : Network n m) (h : Vec (dim G)) {ε : ℚ} (ep : 0 < ε) :
    let D := QueryBudget.graphSize G
    let z := (solve G h ε).value
    (Barrier.interior G z.1 ∧ z.2 = pairing z.1 h ∧
      ∀ y, (∀ r ∈ rows G, 0 ≤ realSlack r y) → (z.2 : ℝ)-realObjective h y < ε) ∧
    (∀ a b : ℕ, magnitude h ε ≤ 2^a*D^b →
      (solve G h ε).ops ≤ 1300040*D^2*(D.sqrt+1)*(a+b+3)*(1+Nat.clog 2 D)) ∧
    (∀ a b : ℕ, Nat.clog 2 (magnitude h ε) ≤ a*D*(1+Nat.clog 2 D)^b →
      (solve G h ε).ops ≤ 1300040*D^3*(D.sqrt+1)*(a+2)*(1+Nat.clog 2 D)^(b+1)) ∧
    (∀ (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ),
      let a := PhysicalPricing.reply hn hm b
      a.label ∈ Island.minimizers G b ∧ a.paths.length ≤ k n m*(G.nE+G.nV) ∧
      Feasible G b (GeneratorAssembly.interpret a.den a.paths) ∧
      (Island.EdgePriceQuery.bill b a.label : ℚ) < 2*(RawPaths.rewardUnits a.paths : ℚ)/a.den+1) :=
  ⟨solve_real_spec G h ep,polynomial_precision G h ε,high_precision G h ε,
    fun hn hm b => PhysicalPricing.reply_spec hn hm b⟩

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.ValueQuery
