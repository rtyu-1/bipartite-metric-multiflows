import Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingDegree
import Multiflow.Results.Unweighted.DoubleCliqueDoubledColorBudgets

/-! Integer same-color paths from the terminal isolating cuts, followed
by physical superposition and division by two on the original edges. -/
namespace Multiflow.DoubleClique.Island.IsolatingCuts
open Pooling
open scoped Classical
open private flags from Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private recover_integer from Multiflow.Results.Unweighted.DoubleCliqueDoubledColorBudgets
variable {n m : ℕ} {G : Network n m}

private theorem positive_degree (d : Fin G.nE → ℕ) (F : Stock G) (valid : Feasible G d F)
    (a) (mem : a ∈ F) (pos : 0 < a.2) (t : Terminal n m) (atT : a.1.src = t ∨ a.1.dst = t) :
    0 < degree G d (G.terminal t) := by
  let charge (x : Route G × ℝ) := (flags x.1 t : ℝ) * x.2
  have paid : charge a ≤ terminalLoad F t := by
    apply List.single_le_sum (l := F.map charge) _ _ (List.mem_map_of_mem mem)
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Nat.cast_nonneg _) (valid.1 x hx)
  have hit : 0 < flags a.1 t := by
    rcases atT with h | h <;> simp [flags,h]
  have positive : 0 < charge a := mul_pos (Nat.cast_pos.mpr hit) pos
  exact_mod_cast positive.trans_le (paid.trans (terminalLoad_le valid t))

private theorem positive_color {b : Bool} (d : Fin G.nE → ℕ)
    (inactive : ∀ t : Terminal n m, terminalBlue t ≠ b → degree G d (G.terminal t) = 0)
    {F : Stock G} (valid : Feasible G d F) (a) (mem : a ∈ F) (pos : 0 < a.2) :
    terminalBlue a.1.src = b ∧ terminalBlue a.1.dst = b := by
  have own (t : Terminal n m) (atT : a.1.src = t ∨ a.1.dst = t) : terminalBlue t = b := by
    by_contra wrong
    have live := positive_degree d F valid a mem pos t atT
    simp [inactive t wrong] at live
  exact ⟨own _ (Or.inl rfl),own _ (Or.inr rfl)⟩

/-- Free integral paths between distinct terminals of the designated color.
The only flow hypotheses are cut lower bounds and zero degree at the
other terminals. The latter will follow from the shared capacities. -/
theorem integral_stock_of_cuts (dual : PinnedDuality G)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (b : Bool) (d : Fin G.nE → ℕ)
    (eu : InnerEuler G d) (quota : Terminal n m → ℕ)
    (off : ∀ t, terminalBlue t ≠ b → quota t = 0)
    (inactive : ∀ t : Terminal n m, terminalBlue t ≠ b → degree G d (G.terminal t) = 0)
    (cut : ∀ t, terminalBlue t = b → ∀ X : Finset (Fin G.nV),
      (∀ s, G.terminal s ∈ X ↔ s = t) → quota t ≤ capacity G d X) :
    ∃ H : Stock G, Feasible G d H ∧ OnGrid 1 H ∧ (∑ t,(quota t : ℝ)) ≤ value H ∧
      ∀ a ∈ H, 0 < a.2 → terminalBlue a.1.src = b ∧ terminalBlue a.1.dst = b := by
  obtain ⟨F,hF,high⟩ := stock_of_cuts dual b d quota off cut
  suffices ans : ∃ H : Stock G, Feasible G d H ∧ value F ≤ value H ∧ OnGrid 1 H by
    obtain ⟨H,hH,score,grid⟩ := ans
    exact ⟨H,hH,grid,high.trans score,positive_color d inactive hH⟩
  have ends := positive_color d inactive hF
  cases b with
  | false =>
    apply recover_integer redTag red_metric blue d eu F hF
    intro a ha pos
    obtain ⟨left,right⟩ := ends a ha pos
    have ne := a.1.distinct
    cases hs : a.1.src <;> cases ht : a.1.dst <;> simp_all [redTag,terminalBlue]
  | true =>
    apply recover_integer blueTag blue_metric red d eu F hF
    intro a ha pos
    obtain ⟨left,right⟩ := ends a ha pos
    have ne := a.1.distinct
    cases hs : a.1.src <;> cases ht : a.1.dst <;> simp_all [blueTag,terminalBlue]

/-- Given the two Eulerian budgets of the doubled color graph, terminal
isolating-cut inequalities alone yield a half-integral optimum on the
original physical paths. -/
theorem half_of_isolating_cuts (dual : PinnedDuality G) (red : EulerBound 2 m 1)
    (blue : EulerBound 2 n 1) (c : Fin G.nE → ℕ) (d : Bool → Fin G.nE → ℕ)
    (fit : ∀ e, d false e + d true e ≤ 2 * c e) (eu : ∀ b, InnerEuler G (d b))
    (cut : ∀ (t : Terminal n m) (X : Finset (Fin G.nV)), (∀ s, G.terminal s ∈ X ↔ s = t) →
      2 * degree G c (G.terminal t) ≤ capacity G (d (terminalBlue t)) X) : GridOpt G c 2 := by
  let Q (b : Bool) (t : Terminal n m) := if terminalBlue t = b then 2 * degree G c (G.terminal t) else 0
  have one b := integral_stock_of_cuts dual red blue b (d b) (eu b) (Q b)
    (fun t ht => by simp [Q,ht])
    (fun t ht => by
      have zero := (terminal_budget c d fit cut t).2
      cases h : terminalBlue t <;> cases b <;> simp_all)
    (fun t ht X hx => by simpa [Q,ht] using cut t X hx)
  obtain ⟨R,rv,rg,rs,_⟩ := one false
  obtain ⟨T,tv,tg,ts,_⟩ := one true
  apply half_of_integer_banks c d fit R T rv tv rg tg
  apply le_trans _ (add_le_add rs ts)
  apply le_of_eq
  rw [terminalCeiling,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases h : terminalBlue t <;> simp [Q,h]

end Multiflow.DoubleClique.Island.IsolatingCuts
