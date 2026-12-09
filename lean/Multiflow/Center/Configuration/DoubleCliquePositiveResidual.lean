import Multiflow.Center.Configuration.DoubleCliqueSaturatedCenterUnique
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-! The existence proof reaches the center by assuming a minimal counterexample.
The algorithm reaches it by testing splits and looking for a bridge. Both
arguments use the same network, center potential and saturated flow. -/
namespace Multiflow.DoubleClique.Island
open NoSleeves

/-- How the graph in the central case was obtained. -/
inductive CenterOrigin where
  | minimal
  | scanned

/-- The induction hypothesis attached to a minimal counterexample. -/
structure CenterMinimality {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ) : Prop where
  bad : ¬ GridOpt G c 2
  smaller : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
    (ordinaryMass H d < ordinaryMass G c ∨
      (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) → GridOpt H d 2

/-- Facts established by the algorithm when its split and bridge searches fail. -/
structure CenterScanFacts {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ) : Prop where
  noLoop : ∀ v : Fin G.nV, CutParity.Ordinary G v →
    ∀ e : Fin G.nE, 0 < c e → G.edge e ≠ (v,v)
  noParallel : ∀ v : Fin G.nV, CutParity.Ordinary G v → ¬ ParallelAt G c v
  twoOrdinary : ∀ (v : Fin G.nV) (D : FourFork G c v),
    ∃ i j, i ≠ j ∧ CutParity.Ordinary G (D.neighbor i) ∧ CutParity.Ordinary G (D.neighbor j)
  noBridgeCut : ∀ e : Fin G.nE, ¬ (IsOrdinaryEdge G e ∧ ∃ side : Fin G.nV → Bool,
    side (G.edge e).1 ≠ side (G.edge e).2 ∧
    ∀ f, f ≠ e → IsOrdinaryEdge G f → side (G.edge f).1 = side (G.edge f).2)
  rejected : ∀ (v : Fin G.nV) (D : FourFork G c v) (S : Stock D.network),
    Feasible D.network D.capacity S → value S < terminalCeiling G c

abbrev CenterOrigin.hypotheses {n m : ℕ} (origin : CenterOrigin)
    (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  match origin with
  | .minimal => CenterMinimality G c
  | .scanned => CenterScanFacts G c

/-- The central configuration, with the hypotheses appropriate to its origin. -/
structure CenterCase (n m : ℕ) (origin : CenterOrigin) where
  G : Network n m
  c : Fin G.nE → ℕ
  normal : UnitFour G c
  one : ∀ e, c e = 1
  noDirect : NoDirect c
  conn : Connected c
  uniquePin : minimizers G c = {SaturatedCenter.pin G}
  saturated : ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F
  strictRed : ∀ a, 2 * degree G c (G.terminal (.inl a)) < ∑ i, degree G c (G.terminal (.inl i))
  strictBlue : ∀ b, 2 * degree G c (G.terminal (.inr b)) < ∑ i, degree G c (G.terminal (.inr i))
  hypotheses : origin.hypotheses G c

abbrev UniqueCenterFailure (n m : ℕ) := CenterCase n m .minimal
abbrev PositiveCenterResidual (n m : ℕ) := CenterCase n m .scanned

namespace CenterCase
variable {n m : ℕ}

/-- Recover the original minimal obstruction for the existence proof. -/
abbrev toNormalizedObstruction (B : UniqueCenterFailure n m) : NormalizedObstruction n m 2 :=
  ⟨B.G, B.c, B.normal, CenterMinimality.bad B.hypotheses, CenterMinimality.smaller B.hypotheses⟩

abbrev bad (B : UniqueCenterFailure n m) := CenterMinimality.bad B.hypotheses
abbrev smaller (B : UniqueCenterFailure n m) := CenterMinimality.smaller B.hypotheses
abbrev smallerMass (B : UniqueCenterFailure n m) := B.toNormalizedObstruction.smallerMass

abbrev noLoop (B : PositiveCenterResidual n m) := CenterScanFacts.noLoop B.hypotheses
abbrev noParallel (B : PositiveCenterResidual n m) := CenterScanFacts.noParallel B.hypotheses
abbrev twoOrdinary (B : PositiveCenterResidual n m) := CenterScanFacts.twoOrdinary B.hypotheses
abbrev noBridgeCut (B : PositiveCenterResidual n m) := CenterScanFacts.noBridgeCut B.hypotheses
abbrev rejected (B : PositiveCenterResidual n m) := CenterScanFacts.rejected B.hypotheses

theorem loopScan {origin : CenterOrigin} (B : CenterCase n m origin) (hk : 0 < (2 : ℕ))
    (dual : ∀ H : Network n m, PinnedDuality H) (t : Terminal n m)
    (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v) :
    ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v) := by
  cases origin with
  | minimal => exact LoopReduction.no_positive_loop B.toNormalizedObstruction hk dual t v ord
  | scanned => exact B.noLoop v ord

theorem parallelScan {origin : CenterOrigin} (B : CenterCase n m origin) (hk : 0 < (2 : ℕ))
    (dual : ∀ H : Network n m, PinnedDuality H)
    (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v)
    (loopless : ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v)) : ¬ ParallelAt B.G B.c v := by
  cases origin with
  | minimal => exact no_parallel_at_minimal B.toNormalizedObstruction hk dual v ord loopless
  | scanned => exact B.noParallel v ord

end CenterCase
end Multiflow.DoubleClique.Island
