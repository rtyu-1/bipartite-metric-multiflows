import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineArcs
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposition

namespace Multiflow.DoubleClique.LineFlow

/-- The three terminal positions 0, 1 and 2 realize the complete
bipartite metric of K₁,₂. An optimal physical multiflow is integral. -/
theorem generalBound_one_two : GeneralBound 1 2 1 :=
  one_two_of_optimal_arcs integral_line_arcs integralDecomposition

end Multiflow.DoubleClique.LineFlow
