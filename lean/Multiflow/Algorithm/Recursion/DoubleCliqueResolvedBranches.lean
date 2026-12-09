import Multiflow.Center.Configuration.DoubleCliqueActualCenterResidual
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRounding
import Multiflow.Existence.Bridges.DoubleCliqueBridgeCompact
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartComplete

/-! Consequences of the decisions returned by the actual four-port program:
solve all frozen components together, lift an integral pooled square, or
repair a detected ordinary bridge by smaller Eulerian recursive calls. -/
namespace Multiflow.DoubleClique.Island.WeightedComponent

open EdgePriceQuery PositiveEdgeStep NoSleeves CutParity
variable {n m : ℕ} {G : Network n m}

/-- The local integer solver is justified by normalized small-part recursion. -/
theorem smallEuler (r : ℕ) (hr : 0 < r) (B : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (ok : ∀ H d, (B H d).check d = true) : EulerBound 2 r 1 := by
  apply eulerBound_iff_unitFour.mpr
  intro H d norm
  let F := TwoSide.SmallPartDriver.construct hr B ok H d norm
  exact ⟨GeneratorAssembly.interpret 1 F.val,F.property⟩

variable (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
  (one : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c) (nd : NoDirect c) (conn : Connected c)
  (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))

variable (backend : (r : ℕ) → (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
  (checked : ∀ r H d, (backend r H d).check d = true)

/-- The returned nonempty cut supplies the physical seams. No component
rank, dominant terminal, local integral optimum or matching is a premise. -/
noncomputable def resolveCut (es : List (Fin G.nE)) (hit : run hn hm c normal loopless W = .cut es) :
    {F : Stock G // Optimal G c F ∧ OnGrid 2 F} := by
  have proof := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at proof
  have failed := failed_splits_of_no_split hn hm c normal loopless W (by intro v i; rw [hit]; simp)
  have noneAt := (PhysicalForks.scan_none W G c normal loopless).mp failed
  have core := ForkCoreScan.core_after_tests hn hm c normal one (fun v _ => loopless v) W exactW
    (fun v hv => ⟨_,noneAt v hv⟩)
  let F : Frozen.Instance n m := ⟨G,c,one,core,es,proof.2⟩
  have connected : Frozen.Connected F := by
    intro u v ou ov
    obtain ⟨s,walk,live⟩ := conn u v ou ov
    exact links_of_walk s walk live
  exact Frozen.construct F normal connected proof.1 hn hm nd backend checked

include one nd conn exactW checked in
theorem resolveSquare (hit : run hn hm c normal loopless W = .square) : GridOpt G c 1 := by
  have h := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at h
  let tag := MidpointQuery.bankTag G c ⟨0,by omega⟩ ⟨0,by omega⟩
  have even : InnerEuler G c := fun v hv => normal.2 v hv ▸ (show Even 4 from ⟨2,rfl⟩)
  obtain ⟨J,opt,grid⟩ := smallEuler 2 (by decide) (backend 2) (checked 2)
    (Pooling.network G tag) c (Pooling.innerEuler G tag c even)
  obtain ⟨F,f,_,_,gr⟩ := h J opt
  exact ⟨F,f,gr 1 grid⟩

include one nd conn exactW checked in
theorem resolveBridge (hit : run hn hm c normal loopless W = .center)
    (e : Fin G.nE) (bridge : BridgeSearch.scan G = some e)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
      ordinaryMass H d < ordinaryMass G c → GridOpt H d 2) (first : Bool) : GridOpt G c 2 := by
  have valid := run_correct hn hm c normal one loopless nd conn W exactW
  rw [hit] at valid
  have ord := (PositiveSweep.mem_ordinaryEdges e).mp (List.mem_of_find?_eq_some bridge)
  exact BridgeRouting.recursive_step_unit_four hn hm c normal nd valid.1 one conn e ord (BridgeSearch.side G e)
    (BridgeSearch.crosses G e ord (List.find?_some bridge)) (BridgeSearch.closed G e) W exactW
    (smallEuler m (by omega) (backend m) (checked m)) (smallEuler n (by omega) (backend n) (checked n))
    recur first

end Multiflow.DoubleClique.Island.WeightedComponent
