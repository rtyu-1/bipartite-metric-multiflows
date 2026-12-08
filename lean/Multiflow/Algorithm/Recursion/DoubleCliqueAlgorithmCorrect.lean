import Multiflow.Algorithm.Recursion.DoubleCliqueResolvedBranches
import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalSpectrum
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCleanup
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

/-! The complete four-port recursion, with just the geometric classification
of a reached bridgeless center as its final geometric input. The induction
is on ordinary edge mass, then vertex count. The checked LP answers serve
both the value queries and the primal/dual capacity-reduction certificate. -/
namespace Karzanov.DoubleClique.AlgorithmCorrect
open Island NoSleeves EdgePriceQuery PositiveEdgeStep WeightedComponent GeneratorAssembly
variable {n m : ℕ}

/-- Rational primal/dual certificates on the input and queried networks,
including the pooled networks with one terminal part of size two. -/
abbrev LP := {a b : ℕ} → (U : Network a b) → (Fin U.nE → ℕ) → Answer U
abbrev Checked (lp : LP) := ∀ {a b : ℕ} (U : Network a b) (c : Fin U.nE → ℕ), (lp U c).check c = true

abbrev Classified (n m : ℕ) := ∀ B : PositiveCenterResidual n m, HasCanonicalLayout B.G

private theorem grid_two_of_one {G : Network n m} {c : Fin G.nE → ℕ} (sol : GridOpt G c 1) :
    GridOpt G c 2 := by
  obtain ⟨F,opt,gr⟩ := sol
  refine ⟨F,opt,?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := gr z hz
  exact ⟨2*a,by push_cast; norm_num at ha ⊢; linarith⟩

/-- Each successful split or pure corner explicitly expands the supplied
recursive stock. The bridgeless residual has the actual parent graph. -/
private theorem cleanStep (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (classify : Classified n m) (G : Network n m) (c : Fin G.nE → ℕ) (norm : UnitFour G c)
    (one : ∀ e, c e = 1) (ll : PhysicalForks.Loopless G c) (nd : NoDirect c) (conn : Connected c)
    (lessMass : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
      ordinaryMass H d < ordinaryMass G c → GridOpt H d 2)
    (lessVertices : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
      ordinaryMass H d ≤ ordinaryMass G c → H.nV < G.nV → GridOpt H d 2) : GridOpt G c 2 := by
  let W : ValueOracle n m := fun H d => (lp H d).doubled
  have exactW (H : Network n m) : ExactValue H (W H) :=
    exactValue_of_checked H (by omega) (by omega) (lp H) (ok H)
  let small (r : ℕ) (H : Network 2 r) := lp H
  have pass (r : ℕ) (H : Network 2 r) (d) : (small r H d).check d = true := ok H d
  have valid := run_correct hn hm c norm one ll nd conn W exactW
  cases decision : WeightedComponent.run hn hm c norm ll W with
  | split v i =>
    rw [decision] at valid
    obtain ⟨ord,vertices,normal,lift⟩ := valid
    let D := ForkValueScan.child (PhysicalForks.atVertex G c norm ll v ord) i
    exact lift 2 (by decide) (lessVertices D.network D.capacity normal D.ordinaryMass_le vertices)
  | tag child =>
    rw [decision] at valid
    obtain ⟨_,unit,_,_,drop,lift⟩ := valid
    exact lift 2 (by decide) (lessMass _ _ (unitFour_corner c child.edge unit
      child.red child.blue child.corner norm) (by omega))
  | cut es =>
    let F := resolveCut hn hm c norm one ll nd conn W exactW small pass es decision
    exact ⟨F.val,F.property⟩
  | square =>
    exact grid_two_of_one (resolveSquare hn hm c norm one ll nd conn W exactW small pass decision)
  | center =>
    cases bridge : BridgeSearch.scan G with
    | some e => exact resolveBridge hn hm c norm one ll nd conn W exactW small pass decision e bridge lessMass false
    | none =>
      let B := centerResidual hn hm c norm one ll nd conn W exactW decision bridge
      obtain ⟨a,b,f,⟨L⟩⟩ := classify B
      have sol : GridOpt B.G (fun _ => 1) 2 :=
        L.gridOpt (pinned_minmax B.G (by omega) (by omega))
          (smallEuler m (by omega) (small m) (pass m)) (smallEuler n (by omega) (small n) (pass n))
      exact (funext one).symm ▸ sol

/-- Bound the clean callback by both induction indices. A mass-decreasing
recursive call can start with any number of vertices. -/
private theorem within (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (classify : Classified n m) (w s : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (norm : UnitFour G c)
    (mass : ordinaryMass G c ≤ w) (vertices : G.nV ≤ s) : GridOpt G c 2 := by
  induction w using Nat.strong_induction_on generalizing s G with
  | h w outer =>
    induction s using Nat.strong_induction_on generalizing G with
    | h s inner =>
      apply Cleanup.solve (by decide) (Sum.inl ⟨0,by omega⟩)
        (fun H => pinned_minmax H (by omega) (by omega)) (w:=w) (s:=s) ?_ G c norm mass vertices
      intro H d normal one ll nd conn budget size
      apply cleanStep hn hm lp ok classify H d normal one ll nd conn
      · intro J b hj decrease
        exact outer (ordinaryMass J b) (decrease.trans_le budget) J.nV J b hj le_rfl le_rfl
      · intro J b hj nonincrease decrease
        exact inner J.nV (decrease.trans_le size) J b hj (nonincrease.trans budget) le_rfl

/-- Every normalized unit-four input is solved, including loops, inactive
edge records, terminal edges and several ordinary components. -/
theorem fromClassifiedCenter (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (classify : Classified n m) (G : Network n m) (c : Fin G.nE → ℕ) (norm : UnitFour G c) :
    GridOpt G c 2 :=
  within hn hm lp ok classify (ordinaryMass G c) G.nV G c norm le_rfl le_rfl

theorem fromNoResidual (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (impossible : PositiveCenterResidual n m → False)
    (G : Network n m) (c : Fin G.nE → ℕ) (norm : UnitFour G c) : GridOpt G c 2 :=
  fromClassifiedCenter hn hm lp ok (fun B => (impossible B).elim) G c norm

private def fractional {G : Network n m} (ans : Answer G) : CapacityReduction.Fractional G :=
  ⟨ans.pathDen,ans.paths,ans.dualDen,ans.lengths⟩

private theorem fractional_ok {G : Network n m} (lp : LP) (ok : Checked lp) (c : Fin G.nE → ℕ) :
    (fractional (lp G c)).check c = true := (Bool.and_eq_true_iff.mp (ok G c)).1

/-- Original-edge half-grid counts at arbitrary inner-Eulerian capacities. -/
noncomputable def solveEuler (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (classify : Classified n m) (G : Network n m) (c : Fin G.nE → ℕ) (euler : InnerEuler G c) :
    {ps : Counts G // Optimal G c (interpret 2 ps) ∧ OnGrid 2 (interpret 2 ps)} :=
  CapacityReduction.solveEuler c euler (by decide) (fractional (lp G c)) (fractional_ok lp ok c)
    (BoundedReduction.ofUnitGrid (by decide) (fromClassifiedCenter hn hm lp ok classify))

/-- Original-edge quarter-grid counts at arbitrary integral capacities.
The same LP backend initializes the algorithm on doubled capacities. -/
noncomputable def solveGeneral (hn : 2 ≤ n) (hm : 2 ≤ m) (lp : LP) (ok : Checked lp)
    (classify : Classified n m) (G : Network n m) (c : Fin G.nE → ℕ) :
    {ps : Counts G // Optimal G c (interpret 4 ps) ∧ OnGrid 4 (interpret 4 ps)} :=
  CapacityReduction.solveGeneral (k:=2) c (by decide)
    (fractional (lp G (doubleCapacity (G:=G) c))) (fractional_ok lp ok _)
    (BoundedReduction.ofUnitGrid (by decide) (fromClassifiedCenter hn hm lp ok classify))

end Karzanov.DoubleClique.AlgorithmCorrect
