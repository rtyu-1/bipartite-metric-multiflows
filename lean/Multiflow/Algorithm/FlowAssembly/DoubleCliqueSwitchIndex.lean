import Multiflow.Algorithm.UnitReduction.DoubleCliqueFourValentSwitch
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadIndex

/-! The external edges occupy the initial interval of the switch edge numbering.
A single comparison therefore decides whether a path step survives projection. -/

namespace Multiflow.DoubleClique.FourValent

variable {n m : ℕ} (G : Network n m) (he : InnerEuler G (fun _ => 1))

include he in
private theorem port_count (o : Ord G) :
    width o + width o = degree G (fun _ => 1) o.val := by
  obtain ⟨k,hk⟩ := he _ (of_decide_eq_true o.property)
  unfold width
  omega

/-- A switch with d incidences contributes d rows of d+1 sites. -/
theorem switch_vertex_count : (graph G he).nV =
    G.nV + ∑ o : Ord G, let d := degree G (fun _ => 1) o.val; d * (d + 1) := by
  simp [graph, Site, DegreeFour.Switch.Site, DegreeFour.Switch.Port, Fintype.card_sigma,
    port_count G he]

/-- Two wires per ordered pair of incidences and one end wire per pair of ports. -/
theorem switch_edge_count : (graph G he).nE =
    G.nE + ∑ o : Ord G, let d := degree G (fun _ => 1) o.val; d * d + d * d + d / 2 := by
  simp [graph, Edge, DegreeFour.Switch.Edge, DegreeFour.Switch.Cell, DegreeFour.Switch.Port,
    Fintype.card_sigma, port_count G he]
  rfl

private def readExternal (f : Fin (graph G he).nE) : Option (Fin G.nE) :=
  if h : f.val < G.nE then some ⟨f.val, h⟩ else none

@[simp] private theorem readExternal_old (e : Fin G.nE) :
    readExternal G he (enum G (.inl e)) = some e := by
  change (if h : e.val < G.nE then some ⟨e.val, h⟩ else none) = some e
  simp [e.isLt]

@[simp] private theorem readExternal_local (o : Ord G) (j : DegreeFour.Switch.Edge (width o)) :
    readExternal G he (enum G (.inr ⟨o, j⟩)) = none := by
  unfold readExternal
  apply dif_neg
  change ¬ G.nE + _ < G.nE
  omega

/-- Decode each numbered switch edge directly from its position in the external block. -/
def switchDecoder : (wiring G he).Decoder where
  edge := readExternal G he
  miss f := by
    obtain ⟨idx, rfl⟩ := (enum G).surjective f
    rcases idx with e | ⟨o,j⟩
    · simp
    · intro _
      rw [numbered_ends]
      simp only [wiring, ends, Equiv.symm_apply_apply, down, Local]
  hit f e := by
    obtain ⟨idx, rfl⟩ := (enum G).surjective f
    rcases idx with old | ⟨o,j⟩
    · intro h
      have hEq : old = e := Option.some.inj (by simpa only [readExternal_old] using h)
      subst e
      refine ⟨rfl, ?_⟩
      rw [numbered_ends]
      simp only [wiring, ends, Equiv.symm_apply_apply, down_loc]
      exact Or.inl (Prod.ext rfl rfl)
    · simp

end Multiflow.DoubleClique.FourValent
