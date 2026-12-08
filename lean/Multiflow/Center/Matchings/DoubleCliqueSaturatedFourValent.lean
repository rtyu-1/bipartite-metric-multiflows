import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion

/-! The degree-four normalization preserves the degree at every true terminal.
Thus a saturated free pairing lifts, and a saturated grid pairing projects
with its grid unchanged, even though transport may cut intermediate walks. -/
namespace Multiflow.DoubleClique.FourValent
noncomputable section
variable {n m k : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}

private theorem ceiling_eq
    (term : ∀ t, degree H d (H.terminal t) = degree G c (G.terminal t)) :
    terminalCeiling H d = terminalCeiling G c := by
  simp only [terminalCeiling,term]

private theorem saturated_of_gain {F : Stock G} {J : Stock H}
    (hf : Feasible G c F) (sat : SaturatedPairing G c F) (hj : Feasible H d J)
    (gain : value F ≤ value J) (term : terminalCeiling G c = terminalCeiling H d) :
    SaturatedPairing H d J := by
  apply (ceiling_iff_saturated hj).mp
  apply (value_le_ceiling hj).antisymm
  rwa [(ceiling_iff_saturated hf).mpr sat,term] at gain

theorem Wiring.lift_saturated (D : Wiring G H c d)
    (term : ∀ t, degree H d (H.terminal t) = degree G c (G.terminal t))
    (F : Stock G) (hf : Feasible G c F) (sat : SaturatedPairing G c F) :
    ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J := by
  obtain ⟨J,hj,gain,_⟩ := D.lift_stock F hf
  exact ⟨J,hj,saturated_of_gain hf sat hj gain (ceiling_eq term).symm⟩

theorem Wiring.project_saturated_grid (D : Wiring G H c d)
    (term : ∀ t, degree H d (H.terminal t) = degree G c (G.terminal t))
    (J : Stock H) (hj : Feasible H d J) (sat : SaturatedPairing H d J) (grid : OnGrid k J) :
    ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F := by
  obtain ⟨F,hf,gain,hg⟩ := D.project_stock J hj
  exact ⟨F,hf,saturated_of_gain hj sat hf gain (ceiling_eq term),hg _ grid⟩

theorem switch_terminal_degree (G : Network n m) (he : InnerEuler G (fun _ => 1)) (t : Terminal n m) :
    degree (graph G he) (fun _ => 1) ((graph G he).terminal t) = degree G (fun _ => 1) (G.terminal t) := by
  change degree (graph G he) (fun _ => 1) (vnum G (Old (G.terminal t))) = _
  rw [supply_eq]
  exact terminal_degree G he _ (terminal_not_ordinary G t)

/-- Saturated Model S on arbitrary integer capacities reduces to the unit,
degree-four class with identical terminal supplies, real feasibility in the
forward direction and saturated grid feasibility in the reverse direction. -/
theorem normalize_saturated (G : Network n m) (c : Fin G.nE → ℕ) (he : InnerEuler G c) :
    ∃ (H : Network n m) (d : Fin H.nE → ℕ), Island.UnitFour H d ∧
      (∀ t, degree H d (H.terminal t) = degree G c (G.terminal t)) ∧
      (∀ F : Stock G, Feasible G c F → SaturatedPairing G c F →
        ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J) ∧
      ∀ (k : ℕ) (J : Stock H), Feasible H d J → SaturatedPairing H d J → OnGrid k J →
        ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F := by
  let U := SaturatedUnitExpansion.graph G c
  have eu := SaturatedUnitExpansion.innerEuler G c he
  let S := graph U eu
  have term := switch_terminal_degree U eu
  have pad := Pad.terminal_degree S
  refine ⟨Pad.graph S,Pad.cap S,Pad.normal S (ordinary_degree_cases U eu),?_,?_,?_⟩
  · intro t
    exact (pad t).trans ((term t).trans (SaturatedUnitExpansion.terminal_degree G c t))
  · intro F hf sat
    obtain ⟨Ustock,uvalid,usat⟩ := SaturatedUnitExpansion.lift_saturated G c F hf sat
    obtain ⟨Sstock,svalid,ssat⟩ := (wiring U eu).lift_saturated term Ustock uvalid usat
    exact (Pad.wiring S).lift_saturated pad Sstock svalid ssat
  · intro j R rf sat grid
    obtain ⟨Sstock,svalid,ssat,sg⟩ := (Pad.wiring S).project_saturated_grid pad R rf sat grid
    obtain ⟨Ustock,uvalid,usat,ug⟩ := (wiring U eu).project_saturated_grid term Sstock svalid ssat sg
    exact SaturatedUnitExpansion.project_saturated_grid G c Ustock uvalid usat ug

end
end Multiflow.DoubleClique.FourValent

