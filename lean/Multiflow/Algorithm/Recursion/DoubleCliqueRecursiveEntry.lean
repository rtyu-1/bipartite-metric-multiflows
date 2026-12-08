import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkCoreScan
import Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
import Multiflow.Center.Forks.DoubleCliqueNaturalForkSplitting
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Consequence of the three failed split tests on a loopless all-unit core.
The natural-root fork theorem and pinned duality are proved in the imported
modules. No grid-existence assumption enters the transition. -/
namespace Multiflow.DoubleClique.Island.ForkCoreScan

open EdgePriceQuery PositiveEdgeStep

variable {n m : ℕ} {G : Network n m}

/-- On a cleaned all-unit four-valent core, failure of all three tests at
each ordinary vertex excludes every natural ordinary label from every
optimal pinned labeling. Parallel spokes are allowed. -/
theorem core_after_tests (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (one : ∀ e, c e = 1)
    (loopless : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ e, 0 < c e → G.edge e ≠ (v,v))
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (fail : ∀ v, (∀ t, v ≠ G.terminal t) →
      ∃ D : FourFork G c v, ForkValueScan.queryScan W (W G c) D = none) :
    ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) → CoreSite (f.val v) := by
  let dual := fun H : Network n m => pinned_minmax H (by omega : 0<n) (by omega : 0<m)
  apply core_of_scan W exactW fail
  exact naturalForkLossless_of_distinct dual normal loopless
    (NaturalFork.distinctNaturalForkInput_of_duality dual G c normal one)

/-- The hypotheses of the positive sweep follow from the failed queries
at all ordinary vertices and the physical normalization of the graph. -/
theorem sweep_after_tests (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (one : ∀ e, c e = 1)
    (loopless : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ e, 0 < c e → G.edge e ≠ (v,v))
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (fail : ∀ v, (∀ t, v ≠ G.terminal t) →
      ∃ D : FourFork G c v, ForkValueScan.queryScan W (W G c) D = none) :
    PositiveSweep.Correct c (PositiveSweep.run hn hm c W) :=
  PositiveSweep.run_correct hn hm c normal
    (core_after_tests hn hm c normal one loopless W exactW fail) W exactW
    (fun H => pinned_minmax H (by omega) (by omega))

/-- The two successive stages of the unit recursion. A successful split
returns the ordinary vertex and the index of its pairing. -/
def dispatch (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (loopless : PhysicalForks.Loopless G c) (W : ValueOracle n m) :
    (Fin G.nV × Fin 3) ⊕ PositiveSweep.Result G :=
  match PhysicalForks.scan W G c normal loopless with
  | some pair => .inl pair
  | none => .inr (PositiveSweep.run hn hm c W)

def Correct (c : Fin G.nE → ℕ) (normal : UnitFour G c) (loopless : PhysicalForks.Loopless G c) :
    (Fin G.nV × Fin 3) ⊕ PositiveSweep.Result G → Prop
  | .inl (v,i) => ∃ ord : ∀ t, v ≠ G.terminal t,
    let D := ForkValueScan.child (PhysicalForks.atVertex G c normal loopless v ord) i
    D.network.nV < G.nV ∧ UnitFour D.network D.capacity ∧
      ∀ k, 0 < k → GridOpt D.network D.capacity k → GridOpt G c k
  | .inr res => PositiveSweep.Correct c res

/-- One entry point from a cleaned four-valent all-unit graph and a scalar
value oracle, with no label, fork-existence or duality premises. The two
possible recursions reduce the number of vertices or the ordinary mass;
otherwise the entire list of simultaneously frozen edges is certified. -/
theorem dispatch_correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H)) :
    Correct c normal loopless (dispatch hn hm c normal loopless W) := by
  let dual := fun H : Network n m => pinned_minmax H (by omega : 0<n) (by omega : 0<m)
  unfold dispatch
  cases first : PhysicalForks.scan W G c normal loopless with
  | none =>
    apply sweep_after_tests hn hm c normal one (fun v _ => loopless v) W exactW
    intro v ord
    exact ⟨_, (PhysicalForks.scan_none W G c normal loopless).mp first v ord⟩
  | some pair =>
    obtain ⟨v,i⟩ := pair
    obtain ⟨ord,hit⟩ := PhysicalForks.scan_some W G c normal loopless first
    let D := PhysicalForks.atVertex G c normal loopless v ord
    have chosen : ForkValueScan.scan W D = some i :=
      (ForkValueScan.queryScan_eq W exactW D).symm.trans hit
    let P := ForkValueScan.child D i
    exact ⟨ord,P.fewer_vertices,P.unitFour normal,fun _ hk =>
      (ForkValueScan.recursive_step W exactW D dual hk chosen).2⟩

end Multiflow.DoubleClique.Island.ForkCoreScan
