import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalRoutes
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! Before solving a compact tagged shore, retain both tagged-side terminal
colors and every physical edge endpoint. The restricted problem inherits
the same grid theorem and its output rows restore their original labels. -/
namespace Multiflow.DoubleClique.Island.BridgeChildTerminals

open GeneratorAssembly AlgorithmArithmeticSparse ForkGridPhase
variable {n m k : ℕ} {G : Network n m}

private theorem left_smaller {a b r : Nat} (le : a≤b) (grid : EulerBound b r k) : EulerBound a r k := by
  induction le with
  | refl => exact grid
  | step h ih => exact ih (eulerBound_of_addLeft grid)

theorem restrict (grid : EulerBound n m k) {a b : ℕ} (ha : a≤n) (hb : b≤m) : EulerBound a b k :=
  eulerBound_swap (left_smaller hb (eulerBound_swap (left_smaller ha grid)))

/-- The actual scalar-pairing child receives at most `2*E+4` vertices
even when its parent retained many isolated terminals. -/
def run (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (normal : UnitFour G c) (grid : EulerBound n m k)
    (solve : ∀ {a b : ℕ},2≤a → 2≤b → EulerBound a b k → (J : Network a b) →
      (d : Fin J.nE → ℕ) → UnitFour J d → Work (Answer J d k)) : Work (Answer G c k) := by
  let prep := ActiveTerminals.prepare G 2 2
  let T := prep.value
  have dims := ActiveTerminals.part_bounds G 2 2
  have lo : 2≤T.red ∧ 2≤T.blue := by simpa only [Nat.min_eq_left hn,Nat.min_eq_left hm] using dims
  let ans := solve lo.1 lo.2 (restrict grid T.arities.1 T.arities.2.1) T.graph c (T.normal c normal)
  let rows := ans.value.val
  let read := 3*rows.length + 2*(rows.map (fun z => z.1.steps.length)).sum
  exact ⟨T.recover c ans.value,prep.ops+ans.ops+read⟩

theorem size (G : Network n m) : (ActiveTerminals.prepare G 2 2).value.graph.nV ≤ 2*G.nE+4 := by
  simpa [Nat.add_assoc] using ActiveTerminals.size_bound G 2 2

theorem setup (G : Network n m) : (ActiveTerminals.prepare G 2 2).ops ≤
    24*(2*G.nE+5)^2+8*(n+m)*(2*G.nE+5) := by
  simpa [Nat.add_assoc] using ActiveTerminals.prepare_ops G 2 2

end Multiflow.DoubleClique.Island.BridgeChildTerminals
