import Multiflow.Algorithm.FlowAssembly.DoubleCliquePairColorPersistence
import Multiflow.Algorithm.PathRecovery.DoubleCliqueForkCountRead

/-! A successful four-arm split preserves both half-unit colors at each
unchanged archived edge. -/
namespace Multiflow.DoubleClique.Island.FrozenColorCache
open ForkValueScan EdgePriceQuery
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV} (P : FourFork G c v)

theorem after_fork (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (queryGraph P) (queryCapacity P)=W G c)
    (j : Fin G.nE) (keep : ForkRows.kept (v:=v) j) (unit : c j≤1) (old : Frozen c j) :
    Frozen (G:=queryGraph P) (queryCapacity P) (j.castAdd 2) :=
  after_pair P.asRows W exactW dual same j keep unit old

end Multiflow.DoubleClique.Island.FrozenColorCache
