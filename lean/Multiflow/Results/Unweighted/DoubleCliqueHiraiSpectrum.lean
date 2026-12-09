import Multiflow.Results.Fractionality.DoubleCliqueExact
import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer

namespace Multiflow.DoubleClique.HiraiPaths

/-- For two cliques of size at least three, the published even-denominator
transfer is the sole external hypothesis for the unweighted grid classification. -/
theorem unweighted_spectrum_of_hirai (transfer : Hirai75Even) {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∀ k : ℕ, 0 < k → (SameColourPacking.Euler n m k ↔ 2 ∣ k) ∧
      (SameColourPacking.General n m k ↔ 4 ∣ k) := by
  have row : denominators n m = (2,4) := by
    simp [denominators,show ¬ n+m ≤ 3 by omega,show ¬ min n m ≤ 2 by omega]
  have weighted := (exact_spectrum n m (by omega) (by omega)).1.1.2
  rw [row] at weighted
  exact unweighted_spectrum_of_weighted_half transfer hn hm weighted

end Multiflow.DoubleClique.HiraiPaths
