import Multiflow.Algorithm.UnitReduction.DoubleCliqueWeightedComponent
import Multiflow.Center.Configuration.DoubleCliquePositiveCenterFromScan

/-! The physical center residual used by the bridgeless geometry, obtained
from two concrete scan results and the certified LP values. -/
namespace Multiflow.DoubleClique.Island.WeightedComponent
open EdgePriceQuery PositiveEdgeStep NoSleeves CutParity
variable {n m : ℕ} {G : Network n m}

variable (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
  (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c) (nd : NoDirect c) (conn : Connected c)
  (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))

theorem failed_splits_of_no_split (noSplit : ∀ v i, run hn hm c normal loopless W ≠ .split v i) :
    PhysicalForks.scan W G c normal loopless = none := by
  cases h : PhysicalForks.scan W G c normal loopless with
  | none => rfl
  | some pair =>
    obtain ⟨v,i⟩ := pair
    exact (noSplit v i (by simp [run,ForkCoreScan.dispatch,h])).elim

include one nd conn exactW in
/-- A center outcome also certifies that the ordinary subgraph is nonempty:
otherwise the midpoint pin would coincide with the unique center pin. -/
theorem ordinary_of_center (hit : run hn hm c normal loopless W = .center) :
    ∃ v, Ordinary G v := by
  classical
  by_contra absent
  have h := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin m := ⟨0,by omega⟩
  have same : MidpointQuery.label G a b = SaturatedCenter.pin G := by
    apply Subtype.ext
    funext v
    have term : ∃ t, v = G.terminal t := by
      by_contra! no
      exact absent ⟨v,no⟩
    obtain ⟨t,rfl⟩ := term
    rw [(MidpointQuery.label G a b).property, (SaturatedCenter.pin G).property]
  have accepts := (MidpointQuery.accepts_iff (W G) (exactW G) c nd a b).mpr
    ⟨a,b,by rw [same,h.1]; simp⟩
  unfold run at hit
  split at hit <;> try contradiction
  split at hit <;> contradiction

/-- Recover all geometric inputs used by the positive center proof from the
actual return value of the dispatcher and an empty physical bridge scan. -/
noncomputable def centerResidual (hit : run hn hm c normal loopless W = .center)
    (miss : BridgeSearch.scan G = none) : PositiveCenterResidual n m := by
  have valid := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at valid
  let dual := fun H : Network n m => pinned_minmax H (by omega : 0 < n) (by omega : 0 < m)
  have failed := failed_splits_of_no_split hn hm c normal loopless W (by intro w i; rw [hit]; simp)
  let P := CenterProgress.ofScan G c normal one nd valid.1 W exactW dual
    (fun w hw => ⟨_, (PhysicalForks.scan_none W G c normal loopless).mp failed w hw⟩)
  have site := ordinary_of_center hn hm c normal one loopless nd conn W exactW hit
  exact P.toResidual dual conn (fun w _ => loopless w) miss site.choose_spec

include one nd conn exactW in
/-- What a simultaneous center and bridge miss forces on the actual graph.
Every choice of physical pairing loses exactly one ordinary objective unit. -/
theorem centerMissLoss (hit : run hn hm c normal loopless W = .center)
    (miss : BridgeSearch.scan G = none) {v : Fin G.nV} (D : FourFork G c v) :
    ∃ (f : Pinned D.network) (S : Stock D.network), Optimal D.network D.capacity S ∧
      f ∈ minimizers D.network D.capacity ∧ value S = pinnedCost D.capacity f ∧
      value S + 1 = terminalCeiling G c := by
  have valid := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at valid
  let dual := fun H : Network n m => pinned_minmax H (by omega : 0 < n) (by omega : 0 < m)
  have failed := failed_splits_of_no_split hn hm c normal loopless W (by intro w i; rw [hit]; simp)
  let P := CenterProgress.ofScan G c normal one nd valid.1 W exactW dual
    (fun w hw => ⟨_, (PhysicalForks.scan_none W G c normal loopless).mp failed w hw⟩)
  exact P.every_split_unit_loss D dual conn miss

end Multiflow.DoubleClique.Island.WeightedComponent
