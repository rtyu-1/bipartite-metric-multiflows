import Multiflow.Algorithm.Recursion.DoubleCliqueRecursiveEntry
import Multiflow.Center.Configuration.DoubleCliqueCenterDecision
import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSearch

/-! Decisions made by the free weighted constructor on one cleaned, connected,
four-valent component. The final two cases supply the conditions for cutting
and for routing the unique-center instance, respectively. -/
namespace Multiflow.DoubleClique.Island.WeightedComponent

open EdgePriceQuery PositiveEdgeStep NoSleeves
variable {n m : ℕ} {G : Network n m}

inductive Decision (G : Network n m) where
  | split (v : Fin G.nV) (pair : Fin 3)
  | tag (reduction : PositiveSweep.Child G)
  | cut (edges : List (Fin G.nE))
  | square
  | center

/-- Use scalar queries on physical graphs. Successful recursive choices
carry the original vertex/edge number and all data describing the reduction. -/
def run (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (loopless : PhysicalForks.Loopless G c) (W : ValueOracle n m) : Decision G :=
  match ForkCoreScan.dispatch hn hm c normal loopless W with
  | .inl (v,i) => .split v i
  | .inr (.recurse child) => .tag child
  | .inr (.frozen (e::es)) => .cut (e::es)
  | .inr (.frozen []) =>
      if MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ (W G c) then .square else .center

def Correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (loopless : PhysicalForks.Loopless G c) : Decision G → Prop
  | .split v i => ForkCoreScan.Correct c normal loopless (.inl (v,i))
  | .tag child => PositiveSweep.Correct c (.recurse child)
  | .cut es => es ≠ [] ∧ PositiveSweep.Correct c (.frozen es)
  | .square =>
    let tag := MidpointQuery.bankTag G c ⟨0,by omega⟩ ⟨0,by omega⟩
    ∀ H : Stock (Pooling.network G tag), Optimal (Pooling.network G tag) c H →
      ∃ F : Stock G, Optimal G c F ∧ value F = value H ∧
        (∀ e, load F e = load H e) ∧ ∀ k, OnGrid k H → OnGrid k F
  | .center => minimizers G c = {SaturatedCenter.pin G} ∧
      ∀ F : Stock G, Optimal G c F → SaturatedPairing G c F

theorem run_correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (nd : NoDirect c) (conn : Connected c)
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H)) :
    Correct hn hm c normal loopless (run hn hm c normal loopless W) := by
  have ok := ForkCoreScan.dispatch_correct hn hm c normal one loopless W exactW
  unfold run
  generalize h : ForkCoreScan.dispatch hn hm c normal loopless W = result at ok ⊢
  cases result with
  | inl pair =>
    obtain ⟨v,i⟩ := pair
    exact ok
  | inr result =>
    cases result with
    | recurse child => exact ok
    | frozen es =>
      cases es with
      | cons e es => exact ⟨List.cons_ne_nil _ _,ok⟩
      | nil =>
        have failed : PhysicalForks.scan W G c normal loopless = none := by
          cases hs : PhysicalForks.scan W G c normal loopless with
          | none => rfl
          | some p => simp [ForkCoreScan.dispatch, hs] at h
        have core := ForkCoreScan.core_after_tests hn hm c normal one (fun v _ => loopless v) W exactW
          (fun v ov => ⟨_,(PhysicalForks.scan_none W G c normal loopless).mp failed v ov⟩)
        have endgame := CenterDecision.dispatch (W G) (exactW G) c nd conn ok core
          ⟨0,by omega⟩ ⟨0,by omega⟩ (pinned_minmax G (by omega) (by omega))
        by_cases mode : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ (W G c) = true
        · simpa [mode, Correct] using endgame
        · simpa [mode, Correct] using endgame

/-- The scalar backend can certify its answers with arbitrary-denominator
rational paths and edge lengths. In particular this interface does not presume
sharp-grid solutions of the subproblems at which it is queried. -/
theorem run_of_certificates (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ)
    (normal : UnitFour G c) (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (nd : NoDirect c) (conn : Connected c)
    (lp : (H : Network n m) → (Fin H.nE → ℕ) → Answer H)
    (checked : ∀ H d, (lp H d).check d = true) :
    Correct hn hm c normal loopless (run hn hm c normal loopless fun H d => (lp H d).doubled) :=
  run_correct hn hm c normal one loopless nd conn _
    (fun H => exactValue_of_checked H (by omega) (by omega) (lp H) (checked H))


/-- Run the component search on the returned cut IDs. It computes exactly
the vertex sets indexed by the physical sewing theorem. -/
theorem cut_components (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ)
    (normal : UnitFour G c) (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (es : List (Fin G.nE)) (valid : Correct hn hm c normal loopless (.cut es)) (v : Fin G.nV) :
    CutSearch.component G es v = CutParity.zeroComponent G c v :=
  CutSearch.component_eq G c (fun e => by rw [one e]; decide) es valid.2 v

/-- Feed the unique-center result to the physical bridge search. Every hit
can be emptied in a saturating real optimum on the original graph. -/
theorem center_bridge (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ)
    (normal : UnitFour G c) (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (nd : NoDirect c) (valid : Correct hn hm c normal loopless .center)
    (e : Fin G.nE) (hit : BridgeSearch.scan G = some e) :
    ∃ F : Stock G, Optimal G c F ∧ SaturatedPairing G c F ∧ load F e = 0 := by
  have even : InnerEuler G c := by
    intro v ov
    rw [normal.2 v ov]
    exact ⟨2,rfl⟩
  exact BridgeSearch.scan_hit_empty c even nd valid.1 (pinned_minmax G (by omega) (by omega))
    e (one e) hit

end Multiflow.DoubleClique.Island.WeightedComponent
