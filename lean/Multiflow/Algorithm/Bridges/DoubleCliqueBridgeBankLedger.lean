import Multiflow.Existence.Bridges.DoubleCliqueBridgeConstantPair

/-! Retain the center bill together with the tight constants. The shared
entry supplies all gate probes and the baseline for the larger tagged call. -/
namespace Multiflow.DoubleClique.Island.BridgeBankLedger
open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton.Prepared
open BridgeRouting GateQuery EdgePriceQuery
open private constant from Multiflow.Existence.Bridges.DoubleCliqueBridgeConstantPair
open private roots from Multiflow.Algorithm.Bridges.DoubleCliqueGateQuery
variable {n m : ℕ} {G : Network n m}

def measure (G : Network n m) (c : Fin G.nE→ℕ) : Work (ℕ × List (T n m)) :=
  let tab := ownerTable G
  let base := bill c (constant tab.value rfl .center)
  let good := (roots n m).filter fun t => bill c (constant tab.value rfl (natural t)) == base
  ⟨(base,good),tab.ops+(n+m+1)*(12*G.nE+1)⟩

theorem roots_eq (c : Fin G.nE→ℕ) : (measure G c).value.2=(BridgeConstantPair.candidates G c).value := rfl

theorem center_eq (c : Fin G.nE→ℕ) : (measure G c).value.1=BridgeConstantPair.centerBill G c := rfl

theorem measure_ops (c : Fin G.nE→ℕ) : (measure G c).ops≤G.nV*(n+m)+(n+m+1)*(12*G.nE+1) :=
  Nat.add_le_add_right (owner_table_ops G) _

end Multiflow.DoubleClique.Island.BridgeBankLedger
