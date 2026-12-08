import Multiflow.Algorithm.LineMetrics.DoubleCliqueBinaryProjection
import Multiflow.Algorithm.LineMetrics.DoubleCliqueBinaryCutFlow

/-! Every inner Eulerian capacitated physical network admits an optimal
binary transshipment with the prescribed parity on every edge. -/
namespace Multiflow.DoubleClique.LineFlow
open Finset Multiflow.ThreeTerminal
variable {n m : ℕ}

/-- The two-terminal shore and its signed flow certify the same binary profit. -/
theorem binary_cut_certificate (G : Network n m) (c : E G → ℕ) (eu : InnerEuler G c) (bits : Terminal n m → Bool) :
    ∃ (X : Finset (V G ⊕ Bool)) (j : E G → ℤ), Sum.inr true ∈ X ∧ Sum.inr false ∉ X ∧
      ArcFeasible G c (fun e => (j e : ℝ)) ∧ (∀ e, j e%2=(c e : ℤ)%2) ∧
      (∑ e, gradient G (binaryPotential G bits) e*(j e : ℝ)) =
        (weightedBoundary (binL G bits) (binR G bits) c X : ℝ) := by
  classical
  let l := binL G bits
  let r := binR G bits
  obtain ⟨X,j,hi,lo,cap,bal⟩ := two_terminal_parity_flow l r c (Sum.inr true) (Sum.inr false) (by simp) (bin_even G bits c eu)
  have feasible : ArcFeasible G c (fun e => (j e : ℝ)) := by
    refine ⟨bin_conserved G bits j (fun v => ?_),fun e => ?_⟩
    · simpa [l,r] using bal (.inl v)
    · change |(j e : ℝ)| ≤ (c e : ℝ)
      exact_mod_cast (cap e).1
  refine ⟨X,j,hi,lo,feasible,fun e => (cap e).2,?_⟩
  have equality := bin_balance G bits j (.inr true)
  change (∑ e, gradient G (binaryPotential G bits) e*(j e : ℝ)) = (divergence l r j (.inr true) : ℝ) at equality
  rw [bal] at equality
  simpa using equality

theorem binary_optimum (G : Network n m) (c : E G → ℕ) (eu : InnerEuler G c) (bits : Terminal n m → Bool) :
    ∃ j : E G → ℤ, ArcFeasible G c (fun e => (j e : ℝ)) ∧
      (∀ e, j e%2=(c e : ℤ)%2) ∧ ∀ x, ArcFeasible G c x →
        (∑ e, gradient G (binaryPotential G bits) e*x e) ≤ ∑ e, gradient G (binaryPotential G bits) e*(j e : ℝ) := by
  obtain ⟨X,j,hi,lo,feasible,parity,equality⟩ := binary_cut_certificate G c eu bits
  exact ⟨j,feasible,parity,fun x valid => (bin_cut_upper G bits c X hi lo x valid).trans_eq equality.symm⟩

end Multiflow.DoubleClique.LineFlow
