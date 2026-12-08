import Multiflow.Existence.InternalEdges.DoubleCliqueIslandConnectivity
import Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland

/-! The connected ordinary region of the doubled supply graph, with its
actual two copies of every physical edge, satisfies the local island
incidence hypotheses. Edges discarded outside the region are terminal loops. -/
namespace Multiflow.DoubleClique.CutParity

variable {n m p q : ℕ} (G : Network n m)

/-- Only a copy crossing the cut is a boundary stub, and it keeps its
individual assigned root. -/
noncomputable def physicalStub (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (k : Fin (localNetwork G U label).nE) : Option (Terminal p q) :=
  let a := (copyNumber G).symm k
  if (G.edge a.1).1 ∈ U then
    (if (G.edge a.1).2 ∈ U then none else some (label a.1 a.2))
  else if (G.edge a.1).2 ∈ U then some (label a.1 a.2) else none

/-- Turn connectivity of the ordinary region in the original supply graph
into the incidence and connectivity data used by the active row theorem. -/
noncomputable def physicalIsland (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (base : ↥U) (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧
      ∀ w ∈ xs.map Prod.snd, w ∈ U) : Island.LocalIsland (localNetwork G U label) where
  core := Set.range (fun v : ↥U => (vertexNumber G U p q) (.inl v))
  base := (vertexNumber G U p q) (.inl base)
  ordinary := by
    rintro _ ⟨u,rfl⟩ t
    simp [localNetwork]
  stub := physicalStub G U label
  internal := by
    intro k
    obtain ⟨⟨e,b⟩,rfl⟩ := (copyNumber G).surjective k
    by_cases hu : (G.edge e).1 ∈ U <;> by_cases hv : (G.edge e).2 ∈ U
    · intro _
      right
      exact ⟨⟨⟨_,hu⟩,by simp [localNetwork,endpoint,hu]⟩,
        ⟨⟨_,hv⟩,by simp [localNetwork,endpoint,hv]⟩⟩
    · simp [physicalStub,hu,hv]
    · simp [physicalStub,hu,hv]
    · intro _
      left
      simp [localNetwork,endpoint,hu,hv]
  attached := by
    intro k t
    obtain ⟨⟨e,b⟩,rfl⟩ := (copyNumber G).surjective k
    by_cases hu : (G.edge e).1 ∈ U <;> by_cases hv : (G.edge e).2 ∈ U
    · simp [physicalStub,hu,hv]
    · simp only [physicalStub,Equiv.symm_apply_apply,hu,hv,if_true,if_false,Option.some.injEq]
      rintro rfl
      refine ⟨_,⟨⟨_,hu⟩,rfl⟩,Or.inr ?_⟩
      simp [localNetwork,endpoint,hu,hv]
    · simp only [physicalStub,Equiv.symm_apply_apply,hu,hv,if_true,if_false,Option.some.injEq]
      rintro rfl
      refine ⟨_,⟨⟨_,hv⟩,rfl⟩,Or.inl ?_⟩
      simp [localNetwork,endpoint,hu,hv]
    · simp [physicalStub,hu,hv]
  connected := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨xs,walk,inside⟩ := conn v
    obtain ⟨ys,h,he⟩ := local_walk_inside G U label base v xs walk inside
    refine ⟨ys,h,fun k hk => ?_⟩
    obtain ⟨hu,hv⟩ := he k hk
    simp [physicalStub,hu,hv]

/-- Row mass for the doubled local capacity is exactly the sum of the
two assigned families of original boundary stubs. -/
theorem physical_rootMass (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (base : ↥U)
    (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ U)
    (t : Terminal p q) :
    (physicalIsland G U label base conn).rootMass (fun k => (localCap G c U label k : ℝ)) t =
      (rootLoad G c U (fun e => label e true) t : ℝ) +
        (rootLoad G c U (fun e => label e false) t : ℝ) := by
  classical
  let mass (k : Fin (localNetwork G U label).nE) : ℝ :=
    if physicalStub G U label k = some t then (localCap G c U label k : ℝ) else 0
  change (∑ k, mass k) = _
  calc
    _ = ∑ a, mass ((copyNumber G) a) :=
      ((copyNumber G).sum_comp mass).symm
    _ = ∑ e, ∑ b, mass ((copyNumber G) (e,b)) := Fintype.sum_prod_type _
    _ = _ := by
      unfold rootLoad
      push_cast
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hu : (G.edge e).1 ∈ U <;> by_cases hv : (G.edge e).2 ∈ U <;>
        simp [mass, localCap, physicalStub, Fintype.sum_bool, stub, hu, hv]

end Multiflow.DoubleClique.CutParity
