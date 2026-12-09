import Multiflow.Model.Duality.DoubleCliquePathLinearDuality
import Multiflow.Optimization.Pricing.DoubleCliqueContinuousPins
import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPin

/-! Finite pinned duality for the complete bipartite terminal metric,
with arbitrary nonnegative real capacities on the original network. -/
namespace Multiflow.DoubleClique.Island
open Threshold

theorem pinned_minmax {n m : ℕ} (G : Network n m) (hn : 0<n) (hm : 0<m) : PinnedDuality G := by
  intro C nonneg
  obtain ⟨F,l,weights,cap,admissible,_,optimal⟩ := path_linear_duality (G:=G) C nonneg
  obtain ⟨P,left,right,short⟩ := continuous_pins G hn hm l admissible
  have terminals (t : Terminal n m) (θ : ℝ) (pos : 0<θ) (hi : θ≤1) :
      (P (G.terminal t)).round θ=natural t := by
    cases t with
    | inl i =>
      obtain ⟨name,x,y⟩ := left i
      rw [Point.round_left _ x y hi,name]; rfl
    | inr j =>
      obtain ⟨name,x,y⟩ := right j
      rw [Point.round_right _ x y pos hi,name]; rfl
  obtain ⟨_,_,_,f,_,cheap⟩ := exists_pinned_of_gap G P C l nonneg short terminals
  have weak := realWeakDuality _ (pinned_admissible f.val f.property) F weights C cap
  exact ⟨F,f,weights,cap,weak.antisymm (cheap.trans_eq optimal.symm)⟩

end Multiflow.DoubleClique.Island
