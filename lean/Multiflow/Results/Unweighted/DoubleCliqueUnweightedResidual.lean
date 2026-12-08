import Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! A positive-slack component of a maximum unweighted packing cannot
contain two distinct terminals of one clique. Paths in the residual supply
graph may pass through any terminal and may use parallel physical edges. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- Physical reachability using only edges with unused positive capacity. -/
def ResidualReach (c : Fin G.nE → ℕ) (F : Packing G) (u v : Fin G.nV) : Prop :=
  ∃ xs : List (Fin G.nE × Fin G.nV), G.WalksTo u xs v ∧
    ∀ a ∈ xs, edgeLoad F a.1 < (c a.1 : ℝ)

private theorem common_slack (F : Packing G) (p : Path G)
    (slack : ∀ e, p.uses e = true → edgeLoad F e < (c e : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ e, p.uses e = true → d + edgeLoad F e ≤ c e := by
  have finite (S : Finset (Fin G.nE)) : ∃ d : ℝ, 0 < d ∧
      ∀ e ∈ S, p.uses e = true → d + edgeLoad F e ≤ c e := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert e S _ ih =>
      obtain ⟨d, pos, bound⟩ := ih
      by_cases used : p.uses e = true
      · let d' := min d ((c e : ℝ) - edgeLoad F e)
        refine ⟨d', lt_min pos (sub_pos.mpr (slack e used)), ?_⟩
        intro f mem hit
        rcases Finset.mem_insert.mp mem with rfl | inside
        · exact (le_sub_iff_add_le).mp (min_le_right _ _)
        · exact (add_le_add_right (min_le_left _ _) _).trans (bound f inside hit)
      · refine ⟨d,pos,fun f mem hit => ?_⟩
        rcases Finset.mem_insert.mp mem with rfl | inside
        · exact (used hit).elim
        · exact bound f inside hit
  obtain ⟨d, pos, bound⟩ := finite Finset.univ
  exact ⟨d,pos,fun e => bound e (Finset.mem_univ _)⟩

/-- One residual same-clique path increases the objective by a strictly
positive amount while respecting every physical edge capacity. -/
theorem augment_residual (F : Packing G) (valid : Valid c F) (p : Path G)
    (slack : ∀ e, p.uses e = true → edgeLoad F e < (c e : ℝ)) :
    ∃ H : Packing G, Valid c H ∧ mass F < mass H := by
  obtain ⟨d, pos, bound⟩ := common_slack F p slack
  refine ⟨(p,d)::F, ⟨?_,?_⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact pos.le
    · exact valid.1 a tail
  · intro e
    change (if p.uses e then d else 0) + edgeLoad F e ≤ c e
    by_cases h : p.uses e = true
    · simpa [h] using bound e h
    · simpa [h] using valid.2 e
  · change mass F < d + mass F
    linarith

/-- A possibly nonsimple residual walk can be shortened first. In
particular a connected residual component has at most one terminal per clique. -/
theorem residual_separates_clique (F : Packing G) (valid : Valid c F)
    (best : ∀ H : Packing G, Valid c H → mass H ≤ mass F)
    {s t : Terminal n m} (ne : s ≠ t) (same : dist s t = 2) :
    ¬ ResidualReach c F (G.terminal s) (G.terminal t) := by
  rintro ⟨xs, walk, slack⟩
  obtain ⟨ys, wy, simple, sub⟩ := Sewing.erase_walk xs walk
  let p : Path G := ⟨s,t,ne,same,ys,wy,simple⟩
  have free : ∀ e, p.uses e = true → edgeLoad F e < (c e : ℝ) := by
    intro e used
    obtain ⟨a, mem, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp used)
    exact slack a (sub.subset mem)
  obtain ⟨H, hv, higher⟩ := augment_residual F valid p free
  exact (not_le_of_gt higher) (best H hv)

end Multiflow.DoubleClique.SameColourPacking
