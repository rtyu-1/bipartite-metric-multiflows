import Multiflow.Optimization.Pricing.DoubleCliqueContinuousStar
import Multiflow.Model.TerminalMetrics.DoubleCliqueTerminalDistances

/-! Every admissible physical length vector extends the terminal labels
to a nonexpanding pair of star coordinates. -/
namespace Multiflow.DoubleClique.Threshold

theorem continuous_pins {n m : ℕ} (G : Network n m) (hn : 0<n) (hm : 0<m)
    (l : Fin G.nE → ℝ) (adm : Admissible G l) :
    ∃ f : Fin G.nV → Point n m,
      (∀ i, (f (G.terminal (.inl i))).i=i ∧ (f (G.terminal (.inl i))).x=1 ∧ (f (G.terminal (.inl i))).y=0) ∧
      (∀ j, (f (G.terminal (.inr j))).j=j ∧ (f (G.terminal (.inr j))).x=0 ∧ (f (G.terminal (.inr j))).y=1) ∧
      ∀ e, (f (G.edge e).1).gap (f (G.edge e).2) ≤ l e := by
  obtain ⟨d,nonneg,_,own,_,lip,vertex,edge⟩ := exists_terminal_distances adm
  exact continuous_pins_of_distances hn hm l adm.1 d nonneg own lip vertex edge

end Multiflow.DoubleClique.Threshold
