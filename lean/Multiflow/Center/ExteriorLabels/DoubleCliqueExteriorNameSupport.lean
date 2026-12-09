import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorRenaming

namespace Multiflow.DoubleClique.Island.SitePrice

/-- Prescribe the images of two distinct names in a permutation. -/
private theorem perm_pair {α : Type*} [DecidableEq α] (p q i j : α) (pq : p≠q) (ij : i≠j) :
    ∃ σ : Equiv.Perm α, σ p=i ∧ σ q=j := by
  let t := Equiv.swap p i
  have tp : t p=i := Equiv.swap_apply_left p i
  have distinct : i ≠ t q := tp ▸ t.injective.ne pq
  refine ⟨t.trans (Equiv.swap (t q) j), ?_, ?_⟩
  · simpa only [Equiv.trans_apply,tp] using Equiv.swap_apply_of_ne_of_ne distinct ij
  · simp only [Equiv.trans_apply,Equiv.swap_apply_left]

/-- Four root names fit into a four-name subalphabet. The first two
distinct roots get fixed indices, regardless of repetitions in the rest. -/
theorem four_cover {n : ℕ} (h4 : 4≤n) (x₀ x₁ x₂ x₃ : Fin n) (ne : x₀≠x₁) :
    ∃ f : Fin 4 ↪ Fin n, f 0=x₀ ∧ f 1=x₁ ∧ x₂∈Set.range f ∧ x₃∈Set.range f := by
  classical
  let src : Finset (Fin n) := {x₀,x₁,x₂,x₃}
  obtain ⟨A,inc,_,hA⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ src)
    (show src.card ≤ 4 from Finset.card_le_four) (by simpa using h4)
  let e := A.equivFin.trans (finCongr hA)
  let g := e.symm.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : ↥A ↪ Fin n)
  have hit (x : Fin n) (hx : x∈src) : ∃ j, g j=x :=
    ⟨e ⟨x,inc hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  obtain ⟨u,hu⟩ := hit x₀ (by simp [src])
  obtain ⟨v,hv⟩ := hit x₁ (by simp [src])
  have uv : u≠v := fun eq => ne (hu.symm.trans ((congrArg g eq).trans hv))
  obtain ⟨π,zero,one⟩ := perm_pair (0 : Fin 4) 1 u v (by decide) uv
  have range (x : Fin n) (hx : x∈src) : x∈Set.range (π.toEmbedding.trans g) := by
    obtain ⟨j,hj⟩ := hit x hx
    exact ⟨π.symm j, (congrArg g (π.apply_symm_apply j)).trans hj⟩
  exact ⟨π.toEmbedding.trans g,(congrArg g zero).trans hu,(congrArg g one).trans hv,
    range x₂ (by simp [src]),range x₃ (by simp [src])⟩

end Multiflow.DoubleClique.Island.SitePrice
