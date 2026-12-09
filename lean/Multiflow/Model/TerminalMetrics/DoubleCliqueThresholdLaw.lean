import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! The finite threshold distribution gives each grid point the length
of the interval between it and its predecessor, starting at zero. -/
namespace Multiflow.DoubleClique.Threshold

/-- A finite probability distribution whose cumulative mass at each
threshold is that threshold itself. -/
structure Law (grid : Finset ℝ) where
  weight : (↑grid) → ℝ
  nonneg : ∀ t, 0≤weight t
  total : ∑ t, weight t=1
  positive : ∀ t : (↑grid), 0<t.val
  cdf : ∀ z, z∈grid → (∑ t : (↑grid), if t.val≤z then weight t else 0)=z

private theorem cumulative_weights (grid : Finset ℝ) :
    (∀ z ∈ grid, 0 < z) →
    ∃ f : ℝ → ℝ, ∀ z ∈ grid, 0 ≤ f z ∧ (∑ t ∈ grid, if t≤z then f t else 0)=z := by
  classical
  induction grid using Finset.induction_on_max with
  | h0 => exact fun _ => ⟨fun _ => 0, by simp⟩
  | step a g above ih =>
    intro pos
    obtain ⟨f,old⟩ := ih (fun z hz => pos z (Finset.mem_insert_of_mem hz))
    have fresh : a∉g := fun h => (above a h).false
    let mass := ∑ t ∈ g, f t
    have le : mass≤a := by
      rcases g.eq_empty_or_nonempty with rfl | ne
      · simpa [mass] using (pos a (Finset.mem_insert_self ..)).le
      · let m := g.max' ne
        have hm : m∈g := g.max'_mem ne
        have total : mass=m := by
          calc
            mass = ∑ t ∈ g, if t≤m then f t else 0 := Finset.sum_congr rfl
              (fun t ht => (if_pos (g.le_max' t ht)).symm)
            _ = m := (old m hm).2
        exact total.le.trans (above m hm).le
    let f' (t : ℝ) := if t=a then a-mass else f t
    have keep (t) (ht : t∈g) : f' t=f t := if_neg (above t ht).ne
    refine ⟨f',?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with eq|hz
    · subst z
      refine ⟨by simpa [f'] using sub_nonneg.mpr le,?_⟩
      rw [Finset.sum_insert fresh,if_pos (le_refl a),show f' a=a-mass from if_pos rfl]
      have total : (∑ t ∈ g, if t≤a then f' t else 0)=mass :=
        Finset.sum_congr rfl (fun t ht => (if_pos (above t ht).le).trans (keep t ht))
      rw [total,sub_add_cancel]
    · refine ⟨(keep z hz).symm ▸ (old z hz).1,?_⟩
      rw [Finset.sum_insert fresh,if_neg (not_le_of_gt (above z hz)),zero_add]
      exact (Finset.sum_congr rfl (fun t ht => by rw [keep t ht])).trans (old z hz).2

/-- The last grid point is one, so the interval weights give total
mass one as well as the prescribed distribution at each earlier point. -/
theorem Law.exists_of_grid {grid : Finset ℝ} (one : (1:ℝ)∈grid)
    (bounds : ∀ z ∈ grid, 0<z ∧ z≤1) : Nonempty (Law grid) := by
  classical
  obtain ⟨f,h⟩ := cumulative_weights grid (fun z hz => (bounds z hz).1)
  have cdf (z : ℝ) (hz : z∈grid) :
      (∑ t : (↑grid), if t.val≤z then f t.val else 0)=z := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach grid (fun t => if t≤z then f t else 0)).trans (h z hz).2
  refine ⟨⟨fun t => f t.val,fun t => (h _ t.property).1,?_,fun t => (bounds _ t.property).1,cdf⟩⟩
  calc
    _ = ∑ t : (↑grid), if t.val≤1 then f t.val else 0 := Finset.sum_congr rfl
      (fun t _ => (if_pos (bounds _ t.property).2).symm)
    _ = 1 := cdf 1 one

end Multiflow.DoubleClique.Threshold
