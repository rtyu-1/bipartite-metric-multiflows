import Multiflow.Existence.Bridges.DoubleCliqueBridgeVertexDeletion
import Multiflow.Existence.Bridges.DoubleCliqueBranchParity
import Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird
import Multiflow.Algorithm.Certificates.DoubleCliquePricedElimination
import Multiflow.Results.Fractionality.DoubleCliqueShortSpectrum
import Multiflow.Algorithm.UnitReduction.DoubleCliqueClassification

/-! A positive formulation of the remaining large-side rounding question.
The core conditions below contain neither a grid obstruction nor a
minimality assumption. The short line case is proved in this project. -/
namespace Multiflow.DoubleClique
open Island CutParity

structure CentralCore {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ) : Prop where
  normal : UnitFour G c
  unit : ∀ e, c e = 1
  connected : NoSleeves.Connected c
  unique : minimizers G c = {SaturatedCenter.pin G}
  interior : ∃ F : Stock G, Optimal G c F ∧ SaturatedPairing G c F ∧
    ∀ e, IsOrdinaryEdge G e → load F e < 1
  degree_bounds : ∀ v, Ordinary G v →
    2 ≤ (ordinaryEdgesAt G v).card ∧ (ordinaryEdgesAt G v).card ≤ 3
  branch_count : 0 < (branching G).card ∧ Even (branching G).card
  branch_lower : 4 ≤ (branching G).card
  bridgeless : ∀ e, ¬ OrdinaryBridge G e
  connected_without : ∀ v x y, Ordinary G v → Ordinary G x → Ordinary G y → x ≠ v → y ≠ v →
    ∃ xs : PhysicalSteps G, G.WalksTo x xs y ∧ ∀ j ∈ xs.map Prod.fst,
      IsOrdinaryEdge G j ∧ (G.edge j).1 ≠ v ∧ (G.edge j).2 ≠ v
  buffer : ∀ v (D : FourFork G c v) i s, D.neighbor i = G.terminal s →
    (∀ j, j ≠ i → Ordinary G (D.neighbor j)) →
    ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity (Finset.univ.erase i) (1/3) e

/-- On the remaining physical cores it is enough to saturate all terminals
with monochromatic paths of half-integral weight. -/
def CentralCoreRounding (n m : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), CentralCore G c →
    ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F

theorem euler_iff_central_core {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (sq : ∀ H : Network 2 2, PinnedDuality H)
    (single : DistinctNaturalForkInput n m)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1) :
    EulerBound n m 2 ↔ CentralCoreRounding n m := by
  classical
  constructor
  · intro upper G c C
    obtain ⟨F,opt,grid⟩ := upper G c (fun v hv => by rw [C.normal.2 v hv]; decide)
    obtain ⟨H,ho,sat,_⟩ := C.interior
    exact ⟨F,opt.1,(ceiling_iff_saturated opt.1).mp
      ((ho.2 F opt.1).antisymm (opt.2 H ho.1) |>.trans ((ceiling_iff_saturated ho.1).mpr sat)),grid⟩
  · intro round
    by_contra bad
    obtain ⟨B,_⟩ := (half_failure_iff_armed_center hn hm dual sq single red blue square).mp bad
    let t : Terminal n m := .inl ⟨0,by omega⟩
    have core : CentralCore B.G B.c :=
      ⟨B.normal,B.one,B.conn,B.uniquePin,B.saturated_interior (dual _),
       B.ordinary_degree_bounds dual red blue t,B.branching_count dual red blue t,
       (B.four_branching dual red blue (by omega) (by omega)).1,
       B.no_ordinary_bridge dual red blue (by omega) (by omega),
       B.ordinary_connected_without dual red blue (by omega) (by omega),
       fun _ D i s own ord => B.one_arm_third_stock D i s own ord dual⟩
    obtain ⟨F,valid,sat,grid⟩ := round B.G B.c core
    exact B.bad ⟨F,⟨valid,fun H hH => (value_le_ceiling hH).trans_eq
      ((ceiling_iff_saturated valid).mpr sat).symm⟩,grid⟩

theorem spectrum_of_central_core
    (two : ∀ r, 1 ≤ r → EulerBound 2 r 1)
    (dual : ∀ n m, ∀ G : Network n m, PinnedDuality G)
    (single : ∀ n m, 3 ≤ n → 3 ≤ m → DistinctNaturalForkInput n m)
    (round : ∀ n m, 3 ≤ n → 3 ≤ m → CentralCoreRounding n m)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_upper_bounds two LineFlow.generalBound_one_two (fun p q hp hq =>
    (euler_iff_central_core hp hq (dual p q) (dual 2 2) (single p q hp hq)
      (two q (by omega)) (two p (by omega)) (two 2 (by decide))).mpr (round p q hp hq)) hn hm

end Multiflow.DoubleClique
