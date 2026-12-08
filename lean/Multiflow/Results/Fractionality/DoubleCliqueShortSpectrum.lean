import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineBound
import Multiflow.Results.Fractionality.DoubleCliqueSpectrum

namespace Multiflow.DoubleClique

/-- The complete bipartite metrics on two or three terminals have an
integral maximum multiflow for every integer capacity vector. -/
theorem short_exact {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (size : n + m ≤ 3) :
    ExactSpectrum n m (1, 1) := by
  have top : GeneralBound n m 1 := by
    by_cases h : n = 1
    · exact general_mono (by omega) (by omega) LineFlow.generalBound_one_two
    · exact generalBound_swap (general_mono (by omega) (by omega) LineFlow.generalBound_one_two)
  exact ⟨⟨⟨by decide, fun G c _ => top G c⟩, fun _ hk => hk.1⟩,
    ⟨⟨by decide,top⟩, fun _ hk => hk.1⟩⟩

end Multiflow.DoubleClique
