import Multiflow.Model.TerminalMetrics.DoubleCliqueSquareMetric
import Multiflow.Algorithm.LineMetrics.DoubleCliqueBinaryOrientation
import Multiflow.Results.Fractionality.DoubleCliqueSpectrum
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineBound
import Multiflow.Results.Fractionality.DoubleCliqueSmallBridge

/-! The square metric admits an integral optimum in every inner
Eulerian physical graph. There are no restrictions on parallel edges,
loops, capacities or degrees at terminals. -/
namespace Multiflow.DoubleClique.LineFlow

theorem eulerBound_two_two : EulerBound 2 2 1 := by
  intro G c eu
  let p := binaryPotential G (squareBit false)
  let q := binaryPotential G (squareBit true)
  obtain ⟨j,fj,pj,oj⟩ := binary_optimum G c eu (squareBit false)
  obtain ⟨k,fk,pk,ok⟩ := binary_optimum G c eu (squareBit true)
  apply integral_of_two_coordinates c p q _ j k fj fk (fun e => (pj e).trans (pk e).symm) oj ok
  intro a b
  simpa only [p,q,binaryPotential_terminal] using square_distance a b

/-- The five-edge bridge witnesses the necessity of doubling away from
the inner Eulerian class. -/
theorem exact_two_two : ExactSpectrum 2 2 (1,2) := by
  refine ⟨⟨⟨by decide,eulerBound_two_two⟩,fun _ hk => hk.1⟩,
    ⟨⟨by decide,generalBound_of_eulerBound eulerBound_two_two⟩,?_⟩⟩
  intro k hk
  exact Nat.le_of_dvd hk.1 (SmallBridge.general_lower hk.2)

/-- For the small-side family, only the cases with at least three
terminals opposite the two-terminal bank need additional input. -/
theorem two_euler_of_three_le (other : ∀ r, 3 ≤ r → EulerBound 2 r 1) :
    ∀ r, 1 ≤ r → EulerBound 2 r 1 := by
  intro r hr
  rcases (show r=1 ∨ r=2 ∨ 3≤r by omega) with rfl|rfl|large
  · exact fun G c _ => generalBound_swap generalBound_one_two G c
  · exact eulerBound_two_two
  · exact other _ large

end Multiflow.DoubleClique.LineFlow
