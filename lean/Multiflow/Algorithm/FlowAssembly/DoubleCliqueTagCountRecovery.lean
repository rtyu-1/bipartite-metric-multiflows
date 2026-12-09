import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerCountRead
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! Reverse exactly the physical color edit stored in the persistent trace. -/
namespace Multiflow.DoubleClique.Island.CornerCountRead
open GeneratorAssembly PersistentForkLoop OptimizedPricing PureTagResume
variable {n m k : ℕ}

def recover (hn : 0<n) (hm : 0<m) (hk : 0<k) {o : Output n m} (a : ForkTagPhases.Tag hn hm o)
    (answer : {ps : Counts (tagNetwork a.edge a.red a.blue) //
      Optimal _ (cornerCapacity o.capacity a.edge a.color) (interpret k ps)}) :
    {ps : Counts o.graph // Optimal o.graph o.capacity (interpret k ps)} :=
  liftPass hk o.capacity a.edge a.one a.red a.blue a.f a.priced a.banks a.color
    ((UnitEdgeDecision.test_correct o.capacity a.edge a.red a.blue a.f _
      (BoundedQuery.exact_value (G:=tagNetwork a.edge a.red a.blue) hn hm) (pinned_minmax _ hn hm) a.color).mp a.passed) answer

end Multiflow.DoubleClique.Island.CornerCountRead
