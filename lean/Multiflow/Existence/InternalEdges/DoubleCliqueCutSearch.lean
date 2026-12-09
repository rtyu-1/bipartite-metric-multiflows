import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep
import Multiflow.Existence.Reassembly.DoubleCliqueComponentBoundary

/-! Compute the components of the graph cut by the positive-edge sweep on
physical edge IDs. The equality with the components used for sewing is
proved on the cleaned graph, where all edges are live. -/
namespace Multiflow.DoubleClique.Island.CutSearch
open CutParity
variable {n m : ℕ}

private def adjacent (G : Network n m) (cut : List (Fin G.nE))
    (u v : Fin G.nV) : Prop :=
  Ordinary G u ∧ Ordinary G v ∧ ∃ e : Fin G.nE, e ∉ cut ∧ G.Joins e u v

private instance adjacentDec (G : Network n m) (cut : List (Fin G.nE))
    (u v : Fin G.nV) : Decidable (adjacent G cut u v) := by
  unfold adjacent Ordinary Network.Joins
  infer_instance

private def grow (G : Network n m) (cut : List (Fin G.nE)) (xs : Finset (Fin G.nV)) :=
  xs ∪ Finset.univ.filter fun v => ∃ u ∈ xs, adjacent G cut u v

private theorem grow_extends (G : Network n m) (cut : List (Fin G.nE))
    (xs : Finset (Fin G.nV)) : xs ⊆ grow G cut xs := Finset.subset_union_left

private theorem grow_mono (G : Network n m) (cut : List (Fin G.nE))
    {xs ys : Finset (Fin G.nV)} (sub : xs ⊆ ys) : grow G cut xs ⊆ grow G cut ys := by
  intro v hv
  simp only [grow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.elim (fun h => Or.inl (sub h)) fun ⟨u,hu,adj⟩ => Or.inr ⟨u, sub hu, adj⟩

private structure Closure (G : Network n m) (cut : List (Fin G.nE)) (xs : Finset (Fin G.nV)) where
  vertices : Finset (Fin G.nV)
  contains : xs ⊆ vertices
  stable : grow G cut vertices = vertices
  least : ∀ ys, xs ⊆ ys → grow G cut ys = ys → vertices ⊆ ys

private def close (G : Network n m) (cut : List (Fin G.nE))
    (xs : Finset (Fin G.nV)) : Closure G cut xs :=
  if eq : grow G cut xs = xs then ⟨xs, Finset.Subset.rfl, eq, fun _ h _ => h⟩
  else
    let next := close G cut (grow G cut xs)
    ⟨next.vertices, (grow_extends G cut xs).trans next.contains, next.stable,
      fun ys sub hy => next.least ys (hy ▸ grow_mono G cut sub) hy⟩
termination_by G.nV - xs.card
decreasing_by
  have sub := grow_extends G cut xs
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm eq⟩)
  have le : (grow G cut xs).card ≤ G.nV := by simpa using Finset.card_le_univ (grow G cut xs)
  omega

/-- Flood from the indicated ordinary vertex using uncut ordinary edges.
A terminal is assigned an empty component. -/
def component (G : Network n m) (cut : List (Fin G.nE)) (base : Fin G.nV) :
    Finset (Fin G.nV) :=
  if ∀ t, base ≠ G.terminal t then (close G cut {base}).vertices else ∅

/-- Components of the computable cut are exactly the physical components
used in the local-island and grid-sewing theorems. -/
theorem component_eq (G : Network n m) (c : Fin G.nE → ℕ) (live : ∀ e, 0 < c e)
    (cut : List (Fin G.nE)) (answer : PositiveSweep.Correct c (.frozen cut))
    (base : Fin G.nV) : component G cut base = zeroComponent G c base := by
  classical
  by_cases ord : Ordinary G base
  · let A := close G cut {base}
    have step {u v : Fin G.nV} (e : Fin G.nE) (adj : G.Joins e u v)
        (hu : Ordinary G u) (hv : Ordinary G v) : e ∉ cut ↔ cutLength c e = 0 := by
      have oe : IsOrdinaryEdge G e := by
        rcases adj with h | h
        · simpa only [IsOrdinaryEdge,h] using And.intro hu hv
        · simpa only [IsOrdinaryEdge,h] using And.intro hv hu
      constructor
      · intro h
        exact Nat.eq_zero_of_not_pos (fun p => h ((answer.1 e).2 ⟨oe,live e,p⟩))
      · intro h mem
        exact ((answer.1 e).1 mem).2.2.ne' h
    have stable : grow G cut (zeroComponent G c base) = zeroComponent G c base := by
      apply Finset.Subset.antisymm _ (grow_extends _ _ _)
      intro v hv
      simp only [grow,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      rcases hv with old | ⟨u,hu,ou,ov,e,uncut,edge⟩
      · exact old
      · exact (mem_zeroComponent _ _).mpr (.step ((mem_zeroComponent _ _).mp hu) e edge
          ((step e edge ou ov).mp uncut) ov)
    have le : A.vertices ⊆ zeroComponent G c base :=
      A.least _ (Finset.singleton_subset_iff.mpr (zeroComponent_self G c ord)) stable
    have ge : zeroComponent G c base ⊆ A.vertices := by
      intro v hv
      have reach := (mem_zeroComponent _ _).mp hv
      clear hv
      induction reach with
      | start _ => exact A.contains (Finset.mem_singleton_self _)
      | @step u v prev e edge zero ov ih =>
        have ou := zeroComponent_ordinary G c ((mem_zeroComponent _ _).mpr prev)
        rw [← A.stable]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,u,ih,ou,ov,e,(step e edge ou ov).mpr zero,edge⟩)
    simpa [component, show ∀ t, base ≠ G.terminal t from ord, A] using Finset.Subset.antisymm le ge
  · have bad : ¬ ∀ t, base ≠ G.terminal t := ord
    simp only [component,if_neg bad]
    symm
    apply Finset.eq_empty_of_forall_not_mem
    intro v hv
    have reach := (mem_zeroComponent _ _).mp hv
    clear hv
    induction reach with
    | start h => exact ord h
    | step _ _ _ _ _ ih => exact ih


/-- Propagate along an actual uncut edge. -/
theorem crosses_no_uncut (G : Network n m) (cut : List (Fin G.nE)) (base : Fin G.nV)
    (e : Fin G.nE) (ordinary : IsOrdinaryEdge G e) (keep : e ∉ cut) :
    (G.edge e).1 ∈ component G cut base ↔ (G.edge e).2 ∈ component G cut base := by
  by_cases ord : Ordinary G base
  · let A := close G cut {base}
    have move {u v} (ou : Ordinary G u) (ov : Ordinary G v) (adj : G.Joins e u v)
        (hu : u ∈ A.vertices) : v ∈ A.vertices := by
      rw [← A.stable]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,u,hu,ou,ov,e,keep,adj⟩)
    simpa [component, show ∀ t, base ≠ G.terminal t from ord, A] using
      (Iff.intro (move ordinary.1 ordinary.2 (Or.inl rfl))
        (move ordinary.2 ordinary.1 (Or.inr rfl)))
  · simp only [component,if_neg (show ¬ ∀ t, base ≠ G.terminal t from ord),Finset.not_mem_empty,iff_self]

theorem base_mem (G : Network n m) (cut : List (Fin G.nE)) (base : Fin G.nV)
    (ord : Ordinary G base) : base ∈ component G cut base := by
  simpa [component, show ∀ t, base ≠ G.terminal t from ord] using
    (close G cut {base}).contains (Finset.mem_singleton_self base)

/-- If a cut already separates a and b, exploration after deleting every
edge of that cut cannot reach b from a. -/
theorem stays_on_side (G : Network n m) (cut : List (Fin G.nE)) (base : Fin G.nV)
    (side : Fin G.nV → Bool)
    (closed : ∀ e, e ∉ cut → IsOrdinaryEdge G e → side (G.edge e).1 = side (G.edge e).2)
    (v : Fin G.nV) (reached : v ∈ component G cut base) : side v = side base := by
  classical
  by_cases ord : Ordinary G base
  · let S := Finset.univ.filter (fun u => side u = side base)
    have stable : grow G cut S = S := by
      apply Finset.Subset.antisymm _ (grow_extends _ _ _)
      intro w hw
      simp only [grow,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at hw
      rcases hw with old | ⟨u,hu,ou,ow,e,keep,edge⟩
      · exact old
      · have eq : side u = side w := by
          rcases edge with h | h
          · have move := closed e keep (by rw [IsOrdinaryEdge,h]; exact ⟨ou,ow⟩)
            simpa only [h] using move
          · have move := closed e keep (by rw [IsOrdinaryEdge,h]; exact ⟨ow,ou⟩)
            simpa only [h] using move.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans (Finset.mem_filter.mp hu).2⟩
    have sub := (close G cut {base}).least S (by simp [S]) stable
    have actual : v ∈ (close G cut {base}).vertices := by
      simpa [component,show ∀ t, base ≠ G.terminal t from ord] using reached
    exact (Finset.mem_filter.mp (sub actual)).2
  · simp only [component,if_neg (show ¬ ∀ t, base ≠ G.terminal t from ord),Finset.not_mem_empty,iff_self] at reached

end Multiflow.DoubleClique.Island.CutSearch
