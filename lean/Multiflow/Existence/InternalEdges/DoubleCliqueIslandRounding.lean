import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalShares
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueLocalColors

/-! From the exact physical half-share tests to integral island routings. -/
namespace Multiflow.DoubleClique.CutParity
open Island

variable {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (sleeve : Fin G.nE → Bool)

/-- At half shares these are the integer capacities of the actual two
copies, so a successful exact test gives an original local path stock. -/
theorem half_test (dual : PinnedDuality (localNetwork G U label)) (target : ℝ) :
    (∀ f, shareRhs _ (shareBase G c U label sleeve) target f ≤
      (shareRows _ (shareSlope G c U label sleeve) (fun _ => 0)).mulVec (fun _ => 1/2) f) ↔
    ∃ R : Stock (localNetwork G U label),
      Feasible _ (localCap G c U label) R ∧ target ≤ value R := by
  have test := (local_shares_iff G c U label sleeve dual (fun _ => 1/2)
    (fun _ => by constructor <;> norm_num) target (fun _ => 0)).symm
  simpa only [Reaches,Feasible,affineAmount,zero_mul,Finset.sum_const_zero,add_zero,
    shareCap_half,and_assoc] using test

/-- If the exact half-share tests attain the neutral ceiling, one tight
dominance equation on either color gives an integral stock filling each
physical stub of the doubled island. The local Euler hypothesis is derived
directly from the cut of the original network. -/
theorem neutral_integer_of_tests (redTwo : EulerBound 2 q 1) (blueTwo : EulerBound 2 p 1)
    (dual : PinnedDuality (localNetwork G U label)) :
    let J := localNetwork G U label
    let d := localCap G c U label
    let arms := fun t => rootLoad G c U (fun e => label e true) t +
      rootLoad G c U (fun e => label e false) t
    ((∃ i, 2 * arms (.inl i) = ∑ j, arms (.inl j)) ∨
     (∃ i, 2 * arms (.inr i) = ∑ j, arms (.inr j))) →
    (∀ f, shareRhs J (shareBase G c U label sleeve) (terminalCeiling J d) f ≤
      (shareRows J (shareSlope G c U label sleeve) (fun _ => 0)).mulVec (fun _ => 1/2) f) →
    ∃ S : Stock J, Feasible J d S ∧ SaturatedPairing J d S ∧ OnGrid 1 S ∧
      ∀ t e, (J.edge e).1 = J.terminal t ∨ (J.edge e).2 = J.terminal t →
        load S e = (d e : ℝ) := by
  dsimp only
  intro dom tests
  let J := localNetwork G U label
  let d := localCap G c U label
  obtain ⟨R,valid,attains⟩ := (half_test G c U label sleeve dual _).mp tests
  have sat := (ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm attains)
  have round : ∃ S : Stock J, Feasible J d S ∧ SaturatedPairing J d S ∧ OnGrid 1 S := by
    rcases dom with ⟨i,hi⟩ | ⟨i,hi⟩
    · apply Pooling.integral_saturation_of_dominant_red redTwo d
        (doubled_local_innerEuler G c U label) i _ R valid sat
      simpa only [J,d,doubled_root_degree] using hi
    · apply Pooling.integral_saturation_of_dominant_blue blueTwo d
        (doubled_local_innerEuler G c U label) i _ R valid sat
      simpa only [J,d,doubled_root_degree] using hi
  obtain ⟨S,fs,ss,grid⟩ := round
  exact ⟨S,fs,ss,grid,fun t => incident_full_of_terminalLoad fs t (ss.1 t)⟩

variable (roles : Fin G.nE → Bool → Terminal 2 2)

/-- Mixed midpoint islands use two physical roles on each side. -/
theorem mixed_integer_of_tests (two : EulerBound 2 2 1)
    (dual : PinnedDuality (localNetwork G U roles)) :
    let J := localNetwork G U roles
    let d := localCap G c U roles
    (∀ f, shareRhs J (shareBase G c U roles sleeve) (terminalCeiling J d) f ≤
      (shareRows J (shareSlope G c U roles sleeve) (fun _ => 0)).mulVec (fun _ => 1/2) f) →
    ∃ S : Stock J, Feasible J d S ∧ OnGrid 1 S ∧ SaturatedPairing J d S ∧
      ∀ t e, (J.edge e).1 = J.terminal t ∨ (J.edge e).2 = J.terminal t →
        load S e = (d e : ℝ) := by
  dsimp only
  intro tests
  obtain ⟨R,valid,attains⟩ := (half_test G c U roles sleeve dual _).mp tests
  exact mixed_integral_of_two two _ (doubled_local_innerEuler G c U roles)
    ⟨R,valid,(ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm attains)⟩

/-- The pure midpoint target also allows the cross path between its two
owners. Dividing by two converts doubled metric units to the reward used
in the physical dual tests. -/
theorem pure_integer_of_tests (two : EulerBound 2 2 1)
    (dual : PinnedDuality (localNetwork G U roles)) :
    let J := localNetwork G U roles
    let d := localCap G c U roles
    let target := midpointTarget id (fun t => (degree J d (J.terminal t) : ℝ))
    (∀ f, shareRhs J (shareBase G c U roles sleeve) (target / 2) f ≤
      (shareRows J (shareSlope G c U roles sleeve) (fun _ => 0)).mulVec (fun _ => 1/2) f) →
    ∃ S : Stock J, Feasible J d S ∧ OnGrid 1 S ∧ pooledValue id S = target ∧
      (∀ t, terminalLoad S t = (degree J d (J.terminal t) : ℝ)) ∧
      (∀ t e, (J.edge e).1 = J.terminal t ∨ (J.edge e).2 = J.terminal t →
        load S e = (d e : ℝ)) ∧
      ∀ z ∈ S, 0 < z.2 → midpointCompatible z.1.src z.1.dst = true := by
  dsimp only
  intro tests
  obtain ⟨R,valid,attains⟩ := (half_test G c U roles sleeve dual _).mp tests
  apply midpoint_integral_of_two two _ (doubled_local_innerEuler G c U roles)
  refine ⟨R,valid,le_antisymm (pooledValue_le_target id _ R valid.1 (terminalLoad_le valid)) ?_⟩
  rw [pooledValue_id]
  linarith

end Multiflow.DoubleClique.CutParity
