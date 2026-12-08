import Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingCuts
import Multiflow.Results.Fractionality.DoubleCliqueScaling

namespace Multiflow.DoubleClique.Island.IsolatingCuts
open scoped Classical
variable {n m : ℕ} {G : Network n m}

theorem singleton_le_degree (d : Fin G.nE → ℕ) (v : Fin G.nV) :
    capacity G d {v} ≤ degree G d v := by
  unfold capacity degree
  apply Finset.sum_le_sum
  intro e _
  by_cases l : (G.edge e).1 = v <;> by_cases r : (G.edge e).2 = v <;> simp [l,r]

theorem degree_budget (c : Fin G.nE → ℕ) (d : Bool → Fin G.nE → ℕ)
    (fit : ∀ e, d false e + d true e ≤ 2 * c e) (v : Fin G.nV) :
    degree G (d false) v + degree G (d true) v ≤ 2 * degree G c v := by
  unfold degree
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have bound := fit e
  by_cases l : (G.edge e).1 = v <;> by_cases r : (G.edge e).2 = v <;>
    simp [l,r] <;> omega

/-- The singleton cut and the shared doubled edge budgets force every
terminal to receive its whole original degree on its own color. -/
theorem terminal_budget (c : Fin G.nE → ℕ) (d : Bool → Fin G.nE → ℕ)
    (fit : ∀ e, d false e + d true e ≤ 2 * c e)
    (cut : ∀ (t : Terminal n m) (X : Finset (Fin G.nV)), (∀ s, G.terminal s ∈ X ↔ s = t) →
      2 * degree G c (G.terminal t) ≤ capacity G (d (terminalBlue t)) X)
    (t : Terminal n m) :
    degree G (d (terminalBlue t)) (G.terminal t) = 2 * degree G c (G.terminal t) ∧
      degree G (d (!terminalBlue t)) (G.terminal t) = 0 := by
  have root := cut t {G.terminal t} (by intro s; simp [G.terminal_injective.eq_iff])
  have low := root.trans (singleton_le_degree (d (terminalBlue t)) (G.terminal t))
  have high := degree_budget c d fit (G.terminal t)
  cases col : terminalBlue t <;> simp only [col,Bool.not_false,Bool.not_true] at low ⊢ <;> omega

end Multiflow.DoubleClique.Island.IsolatingCuts
