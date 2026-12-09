import Multiflow.Model.Networks.LooseMinimum

/-! The sufficient half of the published threshold criterion. Finite
minimization and elementary weak duality recover an attained optimum. -/
namespace Multiflow.Gamma

/-- If every naturally pinned Γ potential pays at least the requested
reward, a nonnegative real free packing attains that reward. The fifteen
permitted terminal pairs and their rewards are those of GammaInput. -/
def CriterionSufficient : Prop :=
  ∀ (G : Instance) (c : Fin G.nE → ℝ), (∀ e,0≤c e) → ∀ b : ℝ,
    (∀ f : Fin G.nV → Label,NaturalPins G f → b≤realMapCost c f) →
    ∃ F : FreeStock G,FreeValid c F ∧ b≤objective F

theorem minmax_of_criterion (sufficient : CriterionSufficient) : KarzanovMinMax := by
  classical
  intro G c nn
  let maps := Finset.univ.filter (NaturalPins G)
  have mem (f : Fin G.nV → Label) : f∈maps ↔ NaturalPins G f := by simp [maps]
  have witness : maps.Nonempty := ⟨_,(mem _).mpr (Minimum.physicalCenter_pin G)⟩
  obtain ⟨f,pf,least⟩ := maps.exists_min_image (realMapCost c) witness
  obtain ⟨F,valid,lower⟩ := sufficient G c nn _ (fun g hg => least g ((mem g).mpr hg))
  have pin := (mem f).mp pf
  exact ⟨F,f,valid,pin,le_antisymm (free_weak_duality valid pin) lower⟩

theorem criterion_of_minmax (mm : KarzanovMinMax) : CriterionSufficient :=
  fun G c nn b h => (threshold_iff mm G c nn b).mpr h

end Multiflow.Gamma
