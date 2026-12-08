import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedEmptyDebit
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenWork
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedTreeWork

/-! The operation field of the rounded unit solver has one uniform bound
over all positive terminal arities and all normal unit inputs. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed

private abbrev A := queueCoefficient RoundedFrozenPhysical.coefficient
private abbrev K := rankCoefficient A

def unitCoefficient := ClassifiedOriginal.PositiveArity.coefficient (100000000128*2048+10+(K+A)) 6

private theorem leaf_costs (centers : MixedSharp.Classification) (B : ℕ) :
    LeafCosts (@centers) B (K*(1+Nat.clog 2 B)^6) (A*(1+Nat.clog 2 B)^6) := by
  constructor
  · intro n m J z
    exact empty_at (@centers) RoundedFrozenPhysical.coefficient B
  · intro n m J z hn hm D b top dim width _ price data nd reach live
    have paid := RoundedFrozenPhysical.read_work hn hm price data nd reach live dim width top
    have fits : RoundedFrozenPhysical.coefficient≤A := by unfold A queueCoefficient;omega
    exact paid.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ fits)))

theorem unit_work (centers : MixedSharp.Classification) {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    ClassifiedOriginal.UnitBound (ClassifiedOriginal.PositiveArity.unit hn hm
      (fun ha hb => solve (@centers) ha hb)) unitCoefficient 6 :=
  positive_unit_work (@centers) K A (leaf_costs (@centers))
    (by unfold K rankCoefficient;omega) (by unfold A queueCoefficient;omega) hn hm

end Multiflow.DoubleClique.Island.RoundedMixed
