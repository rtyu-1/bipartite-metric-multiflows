import Multiflow.Center.NeighborLabels.DoubleCliqueInactiveOrientation

/-! Partition original edge identifiers into one arm per ordinary site,
active edges, and inactive edges. Only an arm embedding and a physical
edge predicate are needed. -/
namespace Karzanov.DoubleClique.CanonicalCuts
open scoped Classical
variable {S F : Type*}

abbrev ActiveEdge (arm : S ↪ F) (active : F → Bool) :=
  {e : F // e ∉ Set.range arm ∧ active e = true}

abbrev InactiveEdge (arm : S ↪ F) (active : F → Bool) :=
  {e : F // e ∉ Set.range arm ∧ active e = false}

noncomputable def nativeEdges (arm : S ↪ F) (active : F → Bool) :
    S ⊕ ActiveEdge arm active ⊕ InactiveEdge arm active ≃ F := by
  let f : S ⊕ ActiveEdge arm active ⊕ InactiveEdge arm active → F :=
    Sum.elim arm (Sum.elim Subtype.val Subtype.val)
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    rcases x with s | a | i <;> rcases y with t | b | j
    · exact congrArg Sum.inl (arm.injective eq)
    · exact (b.property.1 ⟨s,eq⟩).elim
    · exact (j.property.1 ⟨s,eq⟩).elim
    · exact (a.property.1 ⟨t,eq.symm⟩).elim
    · exact congrArg (fun b => Sum.inr (Sum.inl b)) (Subtype.ext eq)
    · exact Bool.noConfusion (a.property.2.symm.trans ((congrArg active eq).trans j.property.2))
    · exact (i.property.1 ⟨t,eq.symm⟩).elim
    · exact Bool.noConfusion (i.property.2.symm.trans ((congrArg active eq).trans b.property.2))
    · exact congrArg (fun j => Sum.inr (Sum.inr j)) (Subtype.ext eq)
  · intro e
    by_cases h : e ∈ Set.range arm
    · obtain ⟨s,eq⟩ := h
      exact ⟨.inl s,eq⟩
    · cases a : active e with
      | true => exact ⟨.inr (.inl ⟨e,h,a⟩),rfl⟩
      | false => exact ⟨.inr (.inr ⟨e,h,a⟩),rfl⟩

end Karzanov.DoubleClique.CanonicalCuts
