import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralRounding
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! Integral saturation when a blue terminal carries half the blue degree. -/
namespace Multiflow.DoubleClique.Pooling

variable {n m : ℕ} {G : Network n m}

private theorem swap_ceiling (c : Fin G.nE → ℕ) :
    terminalCeiling (swapParts G).network c = terminalCeiling G c := by
  unfold terminalCeiling
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact add_comm _ _

/-- The same degree bound for a blue root, by exchanging the two parts. -/
theorem saturated_blue_degree_le {F : Stock G} {c : Fin G.nE → ℕ}
    (valid : Feasible G c F) (sat : SaturatedPairing G c F) (b : Fin m) :
    2 * degree G c (G.terminal (.inr b)) ≤ ∑ j : Fin m, degree G c (G.terminal (.inr j)) := by
  let D := swapParts G
  have feasible := (D.feasible c F).2 valid
  have saturated : SaturatedPairing D.network c (D.stock F) := by
    apply (ceiling_iff_saturated feasible).mp
    rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr sat]
  exact saturated_red_degree_le feasible saturated b

/-- A dominant blue terminal permits integral saturation by applying the
dominant red theorem after exchanging the two sets of terminals. -/
theorem integral_saturation_of_dominant_blue
    (two : EulerBound 2 n 1) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (b : Fin m) (balance : 2 * degree G c (G.terminal (.inr b)) =
      ∑ j : Fin m, degree G c (G.terminal (.inr j)))
    (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F) :
    ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 1 H := by
  let D := swapParts G
  have feasible := (D.feasible c F).2 valid
  have saturated : SaturatedPairing D.network c (D.stock F) := by
    apply (ceiling_iff_saturated feasible).mp
    rw [D.values, swap_ceiling, (ceiling_iff_saturated valid).mpr sat]
  obtain ⟨H, validH, satH, gridH⟩ := integral_saturation_of_dominant_red
    (G := D.network) two c (D.innerEuler c even) b balance (D.stock F) feasible saturated
  have grid : GridOpt D.network c 1 :=
    ⟨H, ⟨validH, fun J hJ => (value_le_ceiling hJ).trans
      ((ceiling_iff_saturated validH).mpr satH).symm.le⟩, gridH⟩
  exact saturatedGrid_of_gridOpt ⟨F, valid, sat⟩ ((D.gridOpt_iff c 1).mp grid)

end Multiflow.DoubleClique.Pooling
