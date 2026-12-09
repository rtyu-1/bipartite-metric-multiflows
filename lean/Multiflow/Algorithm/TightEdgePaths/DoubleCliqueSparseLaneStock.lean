import Multiflow.Optimization.SupportReduction.DoubleCliqueReverseDecomposition
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueIntegerReply

/-! Recover a physical multiflow from finitely many integral signed flows on
the same edges. Their endpoint work is evaluated against independently chosen
scores and their absolute edge loads share a common capacity budget. -/
namespace Multiflow.DoubleClique.SparseLaneStock
open LineFlow GeneratorAssembly RawPaths
variable {n m k : ℕ} {H : Network n m}

structure Assembly (H : Network n m) (j : Fin k → Fin H.nE → ℤ) where
  rows : Counts H
  searchOps : ℕ
  search_bound : searchOps ≤ k * ((H.nE+1) * (16*(1+H.nE+H.nV)^2))
  size : rows.length ≤ k * H.nE
  edge_load : ∀ e, (loadUnits rows e : ℤ) ≤ ∑ i, |j i e|
  work_le : ∀ q : Fin k → Fin H.nV → ℝ,
    (∀ i s t, q i (H.terminal t) - q i (H.terminal s) ≤ (dist s t : ℝ)) →
    (∑ i, ∑ e, gradient H (q i) e * (j i e : ℝ)) ≤ (rewardUnits rows : ℝ)

/-- One support decomposition per lane. The vector shares these executions
between extraction of route lists and accumulation of the search counter. -/
def assemble (H : Network n m) (j : Fin k → Fin H.nE → ℤ)
    (conserved : ∀ i, Conserved H (fun e => (j i e : ℝ))) : Assembly H j := by
  let traces := Vector.ofFn fun i =>
    let d := ReverseSupport.decompose H (j i) (conserved i)
    (d.val,d.searchOps)
  let axes := List.ofFn fun i : Fin k => traces[i.val].1
  let counts := axes.flatten
  have get (i : Fin k) : traces[i.val] =
      ((ReverseSupport.decompose H (j i) (conserved i)).val,
        (ReverseSupport.decompose H (j i) (conserved i)).searchOps) := Vector.getElem_ofFn i.isLt
  have sumAxes (f : Counts H → ℕ) : (axes.map f).sum =
      ∑ i, f (ReverseSupport.decompose H (j i) (conserved i)).val := by
    simp only [axes,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply,get]
  refine ⟨counts, ∑ i : Fin k, traces[i.val].2, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin k, ((H.nE+1) * (16*(1+H.nE+H.nV)^2)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [get]
        exact ReverseSupport.decompose_search_cost H (j i) (conserved i)
      _ = _ := by simp
  · rw [show counts.length = (axes.map List.length).sum from List.length_flatten, sumAxes]
    calc
      _ ≤ ∑ _i : Fin k, H.nE :=
        Finset.sum_le_sum fun i _ => (ReverseSupport.decompose H (j i) (conserved i)).property.2.2.1
      _ = _ := by simp
  · intro e
    rw [show loadUnits counts e = _ from IntegerReply.load_flatten axes e, sumAxes, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    have bound := (ReverseSupport.decompose H (j i) (conserved i)).property.1 e
    rw [load_interpret,Nat.cast_one,div_one] at bound
    exact_mod_cast bound
  · intro q lip
    rw [show rewardUnits counts = _ from IntegerReply.reward_flatten axes, sumAxes, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    let d := ReverseSupport.decompose H (j i) (conserved i)
    rw [d.property.2.1 (q i)]
    calc
      _ ≤ value (interpret 1 d.val) :=
        List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (lip i a.1.src a.1.dst)
          (nonneg_interpret 1 d.val a ha)
      _ = _ := by simp [value_interpret,d]

/-- A shared denominator and an arbitrary edge-capacity vector suffice.
The returned routes and their numerators are exactly those of the executable
assembly, independent of the potentially real endpoint scores. -/
theorem stock_spec (a : Assembly H j) (D : ℕ) (pos : 0 < D) (cap : Fin H.nE → ℕ)
    (load : ∀ e, (∑ i, |j i e|) ≤ (D : ℤ) * cap e)
    (q : Fin k → Fin H.nV → ℝ)
    (lip : ∀ i s t, q i (H.terminal t) - q i (H.terminal s) ≤ (dist s t : ℝ)) :
    Feasible H cap (interpret D a.rows) ∧ OnGrid D (interpret D a.rows) ∧
    (∑ i, ∑ e, gradient H (q i) e * (j i e : ℝ)) / D ≤ value (interpret D a.rows) := by
  have pd : (0 : ℝ) < D := by exact_mod_cast pos
  refine ⟨⟨nonneg_interpret _ _, fun e => ?_⟩,grid_interpret D pos _,?_⟩
  · rw [load_interpret, div_le_iff₀ pd,mul_comm]
    exact_mod_cast (a.edge_load e).trans (load e)
  · rw [value_interpret]
    exact div_le_div_of_nonneg_right (a.work_le q lip) pd.le

theorem unit_stock (j : Fin k → Fin H.nE → ℤ) (D : ℕ) (pos : 0 < D)
    (conserved : ∀ i, Conserved H (fun e => (j i e : ℝ)))
    (load : ∀ e, (∑ i, |j i e|) ≤ (D : ℤ)) (q : Fin k → Fin H.nV → ℝ)
    (lip : ∀ i s t, q i (H.terminal t) - q i (H.terminal s) ≤ (dist s t : ℝ)) :
    let F := interpret D (assemble H j conserved).rows
    Feasible H (fun _ => 1) F ∧ OnGrid D F ∧
      (∑ i, ∑ e, gradient H (q i) e * (j i e : ℝ)) / D ≤ value F :=
  stock_spec (assemble H j conserved) D pos (fun _ => 1) (by simpa using load) q lip

end Multiflow.DoubleClique.SparseLaneStock
