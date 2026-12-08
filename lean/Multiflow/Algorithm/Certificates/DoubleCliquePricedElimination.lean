import Multiflow.Existence.Reassembly.DoubleCliquePricedAssembly
import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblySewing
import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyStocks
import Multiflow.Existence.Reassembly.DoubleCliqueComponentRounding
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic

/-! Eliminate a positive-price ordinary edge in a minimal obstruction.
Real sewing identifies the feasible share test, integral component rounding
and the physical half-unit matching then contradict the original obstruction. -/
namespace Multiflow.DoubleClique.Island
open scoped Classical
open CutParity CutParity.Recovery SignedRows
variable {n m : ℕ}

private theorem test_duality {B : PricedFailure n m} {fallback : Terminal n m}
    {U : Component B.G B.c} (T : ComponentTest (B : PricedCore n m) U fallback)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (sq : ∀ H : Network 2 2, PinnedDuality H) : PinnedDuality T.network.graph := by
  rcases T with ⟨v,ord,verts,p,q,label,site,chosen,stock,tags⟩
  cases chosen with
  | center => exact dual _
  | midpoint => exact sq _

theorem PricedFailure.impossible (B : PricedFailure n m) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (sq : ∀ H : Network 2 2, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1) : False := by
  classical
  let fallback : Terminal n m := .inl ⟨0,by omega⟩
  obtain ⟨T,_⟩ := simultaneous_component_tests (B : PricedCore n m) hn hm dual fallback
  have mark (e : Fin B.G.nE) (_ : 0 < B.c e) (ord : IsOrdinaryEdge B.G e) (h : 0 < cutLength B.c e) :
      marked B e = true := marked_of_price B e ord h
  have sew (x : Sleeve (B : PricedCore n m).toUnitCore → ℝ) (_ : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
      (routes : ∀ U, (T U).network.routes x) :
      ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e : Sleeve (B : PricedCore n m).toUnitCore,
        tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e := by
    obtain ⟨D,sat,classes,⟨M⟩⟩ := routed_stocks B hn hm dual T x routes
    obtain ⟨S,opt,redLoad⟩ := D.original_sewn_stock M classes (routed_crossings B (dual B.G) D)
      (marked_complete B D) (dual B.G) (original_arms B hn hm dual)
      (terminalLinks B hn hm dual D classes) sat mark B.noDirect B.core
    refine ⟨S,opt,fun e => ?_⟩
    simpa [B.one] using redLoad e.val (marked_of_price B e.val e.property.1 e.property.2.1)
  obtain ⟨F,data⟩ := integral_components_of_sewing (B : PricedCore n m) T hn hm dual (fun U => test_duality (T U) dual sq)
    red blue square sew
  obtain ⟨D,atom,sat,classes,M,traffic⟩ := atomic_component_stocks B hn hm dual T F data
  exact B.bad (D.original_sewn_half M classes (routed_crossings B (dual B.G) D)
    (marked_complete B D) (dual B.G) (original_arms B hn hm dual)
    (terminalLinks B hn hm dual D classes) sat mark B.noDirect atom traffic)

/-- Only the unique-center case remains. The ordinary support is simple,
subcubic, and every ordinary vertex is adjacent to a true terminal. -/
theorem half_failure_iff_armed_center (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (sq : ∀ H : Network 2 2, PinnedDuality H)
    (single : DistinctNaturalForkInput n m)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1) :
    (¬ EulerBound n m 2) ↔ ∃ B : UniqueCenterFailure n m,
      ∀ v, Ordinary B.G v → (∃ e s, B.G.Joins e v (B.G.terminal s)) ∧
        (ordinaryEdgesAt B.G v).card ≤ 3 ∧ ¬ ParallelAt B.G B.c v ∧ ∀ e, B.G.edge e ≠ (v,v) := by
  have dichotomy := half_failure_iff_unique_center hn hm dual single red blue
  constructor
  · intro bad
    rcases dichotomy.mp bad with h | h
    · obtain ⟨B⟩ := h
      exact ⟨B,B.subcubic_at dual (.inl ⟨0,by omega⟩)⟩
    · obtain ⟨B⟩ := h
      exact (B.impossible (by omega) (by omega) dual sq red blue square).elim
  · rintro ⟨B,_⟩
    exact dichotomy.mpr (Or.inl ⟨B⟩)

end Multiflow.DoubleClique.Island
