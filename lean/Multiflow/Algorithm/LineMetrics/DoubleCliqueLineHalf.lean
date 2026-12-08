import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineNumerator
import Multiflow.Existence.Splitting.DoubleCliqueOddOrientation
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead

/-! On a line metric, the two opposite integer roundings of an optimal half-flow
have the same optimal objective. Consequently either rounding can be returned. -/
namespace Multiflow.DoubleClique.LineFlow

open GeneratorAssembly
open private dot place_terminal arcs_value toArcs from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
variable {n m : ℕ} {G : Network n m}

/-- The singleton part occupies the middle of the line. The other part
occupies one or both endpoints. -/
def shortScore (t : Terminal n m) : ℕ :=
  match t with
  | .inl i => if n = 1 then 1 else if i.val = 0 then 0 else 2
  | .inr i => if n = 1 then (if i.val = 0 then 0 else 2) else 1

theorem shortScore_metric (hn : 0 < n) (hm : 0 < m) (line : n + m ≤ 3) :
    ∀ s t : Terminal n m, (dist s t : ℤ) = |(shortScore t : ℤ) - (shortScore s : ℤ)| := by
  have sizes : (n = 1 ∧ m = 1) ∨ (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 1) := by omega
  rcases sizes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- Either valid integral decomposition of this rounded signed flow attains
the line optimum. The opposite rounding is used only in the proof. -/
theorem rounded_optimal (score : Terminal n m → ℕ)
    (metric : ∀ s t, (dist s t : ℤ) = |(score t : ℤ) - (score s : ℤ)|)
    (ps : Counts G) (c : E G → ℕ) (top : Optimal G c (interpret 2 ps))
    (z : E G→ℤ) (odd : ∀ e, if numerator score ps e % 2=0 then z e=0 else z e=1 ∨ z e= -1)
    (balance : ∀ v, (∀ t,v≠G.terminal t) → arcDivergence G z v=0)
    (rows : Counts G) (loads : ∀ e, load (interpret 1 rows) e≤|(roundArc (numerator score ps) z e:ℝ)|)
    (gain : ∀ p : V G→ℝ, MetricPotential G p →
      (∑ e, gradient G p e*(roundArc (numerator score ps) z e:ℝ))≤value (interpret 1 rows)) :
    Optimal G c (interpret 1 rows) ∧ OnGrid 1 (interpret 1 rows) := by
  let x := numerator score ps
  let j := roundArc x z
  have xvalid := numerator_valid score ps c top.1
  have jf := roundArc_valid odd xvalid.2 xvalid.1 balance
  have feasible {y : E G → ℤ} (yf : ArcFeasible G c (fun e => (y e : ℝ)))
      (rows : Counts G) (cap : ∀ e, load (interpret 1 rows) e ≤ |(y e : ℝ)|) :
      Feasible G c (interpret 1 rows) :=
    ⟨nonneg_interpret _ _,fun e => (cap e).trans (yf.2 e)⟩
  refine ⟨⟨feasible jf rows loads,?_⟩,grid_interpret _ (by decide) _⟩
  intro F hf
  apply (top.2 F hf).trans
  let p := linePotential G score
  have met : MetricPotential G p := by
    intro s t
    simp only [p,linePotential,place_terminal]
    exact_mod_cast metric s t
  let z' : E G → ℤ := fun e => -z e
  have odd' (e) : if x e % 2 = 0 then z' e = 0 else z' e = 1 ∨ z' e = -1 := by
    have h := odd e
    change (if x e % 2 = 0 then z e = 0 else z e = 1 ∨ z e = -1) at h
    by_cases he : x e % 2 = 0 <;> simp only [he,if_true,if_false,z'] at h ⊢ <;> omega
  have bz' (v) (hv : ∀ t, v ≠ G.terminal t) : arcDivergence G z' v = 0 := by
    have neg : arcDivergence G z' v = -arcDivergence G z v := by
      simp only [arcDivergence,Multiflow.ThreeTerminal.divergence,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hl : (G.edge e).1 = v <;> by_cases hr : (G.edge e).2 = v <;> simp [hl,hr,z']
    rw [neg,balance v hv,neg_zero]
  let y := roundArc x z'
  have yf := roundArc_valid odd' xvalid.2 xvalid.1 bz'
  let M := decomposeCounts G y yf.1
  have ub := top.2 _ (feasible yf M.val M.property.1)
  have Lgain := gain p met
  have Mgain := M.property.2 p met
  have account (e : E G) : (j e : ℝ) + (y e : ℝ) = 2 * toArcs p (interpret 2 ps) e := by
    apply Eq.trans _ (numerator_half score ps e)
    exact_mod_cast (show j e + y e = x e by
      have h := (roundArc_spec odd xvalid.2 e).1
      have h' := (roundArc_spec odd' xvalid.2 e).1
      change 2 * j e = x e + z e at h
      change 2 * y e = x e + -z e at h'
      omega)
  have total : (∑ e, gradient G p e * (j e : ℝ)) + (∑ e, gradient G p e * (y e : ℝ)) =
      2 * value (interpret 2 ps) := by
    rw [← arcs_value p met,← Finset.sum_add_distrib]
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add,account]
    ring
  linarith

/-- Turn an optimal half-grid path packing into integer paths for the same line metric. -/
def roundCounts (score : Terminal n m → ℕ)
    (metric : ∀ s t, (dist s t : ℤ) = |(score t : ℤ) - (score s : ℤ)|)
    (ps : Counts G) (c : E G → ℕ) (top : Optimal G c (interpret 2 ps)) :
    {L : Counts G // Optimal G c (interpret 1 L) ∧ OnGrid 1 (interpret 1 L)} := by
  let x := numerator score ps
  have xvalid := numerator_valid score ps c top.1
  let orientation := oddOrientation G x xvalid.1
  let z := orientation.val
  have odd := orientation.property.1
  have balance : ∀ v, (∀ t, v ≠ G.terminal t) → arcDivergence G z v = 0 := orientation.property.2
  let j := roundArc x z
  have jf := roundArc_valid odd xvalid.2 xvalid.1 balance
  let L := decomposeCounts G j jf.1
  exact ⟨L.val,rounded_optimal score metric ps c top z odd balance L.val L.property.1 L.property.2⟩

/-- Whole-edge bottlenecks keep the integer certificate independent of the
capacity magnitudes. -/
theorem roundCounts_length (score : Terminal n m → ℕ)
    (metric : ∀ s t, (dist s t : ℤ) = |(score t : ℤ) - (score s : ℤ)|)
    (ps : Counts G) (c : E G → ℕ) (top : Optimal G c (interpret 2 ps)) :
    (roundCounts score metric ps c top).val.length ≤ G.nE := by
  unfold roundCounts
  apply decomposeCounts_length_le_edges
  have hv := numerator_valid score ps c top.1
  let O := oddOrientation G (numerator score ps) hv.1
  exact (roundArc_valid O.property.1 hv.2 hv.1 O.property.2).1

end Multiflow.DoubleClique.LineFlow
