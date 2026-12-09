import Multiflow.Existence.Bridges.DoubleCliqueBridgeCrossPackets
import Multiflow.Existence.Bridges.DoubleCliqueBridgeTwoCompletions
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreCompletion
import Multiflow.Existence.Bridges.DoubleCliqueBranchParityBridgeless

/-! Every ordinary bridge is impossible in the all-center minimum
obstruction. Two tag completions provide compatible half-packets on
the original shores. This also removes the entire two-branch case. -/
namespace Multiflow.DoubleClique.Island
variable {n m : ℕ} (B : UniqueCenterFailure n m)

theorem UniqueCenterFailure.no_ordinary_bridge (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin B.G.nE) : ¬ OrdinaryBridge B.G e := by
  rintro ⟨oe,side,across,closed⟩
  obtain ⟨b,s,t,L,R,far⟩ := B.bridge_two_completions red blue (dual _) hn hm e oe side across closed
    (fun r q color free k => B.bridge_shore_data dual e oe side across closed r q color free k)
  exact B.bad (BridgeSew.sew_shores B e oe side across closed b L R (fun i => far i i))

theorem UniqueCenterFailure.four_branching (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    4 ≤ (branching B.G).card ∧ Even (branching B.G).card := by
  let t : Terminal n m := .inl ⟨0,by omega⟩
  obtain ⟨pos,even⟩ := B.branching_count dual red blue t
  have ne : (branching B.G).card ≠ 2 := by
    intro eq
    obtain ⟨e,h⟩ := B.bridge_of_two_branching dual red blue t eq
    exact B.no_ordinary_bridge dual red blue hn hm e h
  refine ⟨?_,even⟩
  obtain ⟨k,hk⟩ := even
  omega


/-- A minimal obstruction excludes an ordinary bridge by gluing its two shores.
In the algorithmic case the bridge search has already exhausted the ordinary edges. -/
theorem CenterCase.no_ordinary_bridge {origin : CenterOrigin} (B : CenterCase n m origin) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin B.G.nE) : ¬ OrdinaryBridge B.G e := by
  cases origin with
  | minimal => exact UniqueCenterFailure.no_ordinary_bridge B dual red blue hn hm e
  | scanned => exact B.noBridgeCut e

end Multiflow.DoubleClique.Island
