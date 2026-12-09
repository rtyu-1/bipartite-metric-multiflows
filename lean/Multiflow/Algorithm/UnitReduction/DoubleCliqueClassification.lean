import Multiflow.Results.Fractionality.DoubleCliqueSpectrum
import Multiflow.Results.Fractionality.DoubleCliqueSmallStar
import Multiflow.Results.Fractionality.DoubleCliqueSmallBridge

namespace Multiflow.DoubleClique

/-- The small lower bounds are discharged by the physical three-leaf star
and five-edge bridge. The only inputs are the three upper bounds. -/
theorem spectrum_of_upper_bounds
    (two : ∀ r, 1 ≤ r → EulerBound 2 r 1) (line : GeneralBound 1 2 1)
    (large : ∀ n m, 3 ≤ n → 3 ≤ m → EulerBound n m 2)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_upper_and_small_witnesses two line large
    (fun h => (by decide : ¬ (2 : ℕ) ∣ 1) (SmallStar.general_lower h))
    (fun h => (by decide : ¬ (2 : ℕ) ∣ 1) (SmallBridge.general_lower h)) hn hm

end Multiflow.DoubleClique
