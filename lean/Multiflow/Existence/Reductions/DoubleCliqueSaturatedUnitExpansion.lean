import Multiflow.Algorithm.TightEdges.DoubleCliquePrunedEdges
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

/-! Replace integral capacities by physical unit copies and remove inactive
edges. The new graph has the same vertices and the same degree at each
terminal. Feasible stocks transfer with unchanged objective, so saturation
transfers at the terminal ceiling in either direction. -/
namespace Multiflow.DoubleClique.SaturatedUnitExpansion

variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

noncomputable abbrev graph := PrunedEdges.net (UnitExpansion.net G c) (UnitExpansion.cap G c)

private theorem all_one :
    PrunedEdges.cap (UnitExpansion.net G c) (UnitExpansion.cap G c) =
      (fun _ : Fin (graph G c).nE => 1) := funext fun j =>
  Nat.le_antisymm (UnitExpansion.cap_le_one _ _ _) (PrunedEdges.original_pos _ _ j)

theorem degree_eq (v : Fin G.nV) :
    degree (graph G c) (fun _ => 1) v = degree G c v := by
  rw [← all_one,PrunedEdges.degree_eq,UnitExpansion.degree_eq]

theorem terminal_degree (t : Terminal n m) :
    degree (graph G c) (fun _ => 1) ((graph G c).terminal t) = degree G c (G.terminal t) :=
  degree_eq G c (G.terminal t)

theorem innerEuler (even : InnerEuler G c) : InnerEuler (graph G c) (fun _ => 1) := by
  intro v ord
  rw [degree_eq]
  exact even v ord

theorem ceiling_eq : terminalCeiling (graph G c) (fun _ => 1) = terminalCeiling G c := by
  simp only [terminalCeiling,terminal_degree]

theorem lift_feasible (F : Stock G) (valid : Feasible G c F) :
    ∃ H : Stock (graph G c), Feasible (graph G c) (fun _ => 1) H ∧ value H = value F := by
  obtain ⟨H,hv,score⟩ := PrunedEdges.lift_feasible _ _ _ (UnitExpansion.lift_feasible G c F valid)
  exact ⟨H,all_one G c ▸ hv,score.trans (UnitExpansion.lift_value G c F)⟩

theorem lift_saturated (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F) :
    ∃ H : Stock (graph G c), Feasible (graph G c) (fun _ => 1) H ∧
      SaturatedPairing (graph G c) (fun _ => 1) H := by
  obtain ⟨H,hv,score⟩ := lift_feasible G c F valid
  refine ⟨H,hv,(ceiling_iff_saturated hv).mp ?_⟩
  rw [ceiling_eq,score,(ceiling_iff_saturated valid).mpr sat]

/-- Every projected path keeps its weight and terminal endpoints. -/
noncomputable def project (F : Stock (graph G c)) : Stock G :=
  UnitExpansion.projectStock G c (PrunedEdges.projectStock _ _ F)

theorem project_feasible (F : Stock (graph G c)) (valid : Feasible (graph G c) (fun _ => 1) F) :
    Feasible G c (project G c F) :=
  UnitExpansion.project_feasible G c _ (PrunedEdges.project_feasible _ _ _ ((all_one G c).symm ▸ valid))

theorem project_value (F : Stock (graph G c)) : value (project G c F) = value F := by
  rw [project,UnitExpansion.project_value,PrunedEdges.project_value]

theorem project_grid {k : ℕ} (F : Stock (graph G c)) (grid : OnGrid k F) : OnGrid k (project G c F) := by
  apply UnitExpansion.project_grid
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact grid a ha

theorem project_saturated_grid {k : ℕ} (F : Stock (graph G c))
    (valid : Feasible (graph G c) (fun _ => 1) F) (sat : SaturatedPairing (graph G c) (fun _ => 1) F)
    (grid : OnGrid k F) : ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid k H := by
  have hv := project_feasible G c F valid
  refine ⟨project G c F,hv,(ceiling_iff_saturated hv).mp ?_,project_grid G c F grid⟩
  rw [project_value,(ceiling_iff_saturated valid).mpr sat,ceiling_eq]

end Multiflow.DoubleClique.SaturatedUnitExpansion
