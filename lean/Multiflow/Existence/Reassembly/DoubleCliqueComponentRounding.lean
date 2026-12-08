import Multiflow.Existence.Reassembly.DoubleCliqueComponentBalances

/-! Integral optimal stocks on all physical component networks of a priced
obstruction, assuming real sewing of feasible sleeve shares. -/
namespace Multiflow.DoubleClique.Island

open Finset CutParity SignedRows

variable {n m : ℕ} (B : PricedCore n m) {fallback : Terminal n m}
  (T : (U : Component B.G B.c) → ComponentTest B U fallback)

theorem center_owners_of_sewing (hn : 2 ≤ n) (hm : 2 ≤ m)
    (localDual : ∀ U, PinnedDuality (T U).network.graph)
    (sew : ∀ x : Sleeve B.toUnitCore → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ U, (T U).network.routes x) → ∃ S : Stock B.G, Optimal B.G B.c S ∧
        ∀ e : Sleeve B.toUnitCore, tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e) :
    ComponentTest.CenterOwners B T := by
  classical
  choose r b kind neutral gen using
    (fun U => (T U).generators_of_layout (by omega : 0 < n) (by omega : 0 < m))
  apply center_owners_of_exact_sewing B T localDual
    r b kind neutral sew
  · intro z hz U
    exact (gen U).2 z (hz U)
  · intro U
    have half := (gen U).1
    simpa only [(T U).base_capacity] using half

theorem integral_components_of_sewing (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ G : Network n m, PinnedDuality G) (localDual : ∀ U, PinnedDuality (T U).network.graph)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1)
    (sew : ∀ x : Sleeve B.toUnitCore → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ U, (T U).network.routes x) → ∃ S : Stock B.G, Optimal B.G B.c S ∧
        ∀ e : Sleeve B.toUnitCore, tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e) :
    ∃ F : (U : Component B.G B.c) → Stock (T U).network.graph, ∀ U,
      let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      Optimal t.network.graph d (F U) ∧ OnGrid 1 (F U) ∧
        value (F U) = J.constantRow t.site (fun e => (d e : ℝ)) ∧
        ∀ e s, J.stub e = some s → load (F U) e = (d e : ℝ) := by
  exact integral_component_stocks T red blue square (center_owners_of_sewing B T hn hm localDual sew)

end Multiflow.DoubleClique.Island
