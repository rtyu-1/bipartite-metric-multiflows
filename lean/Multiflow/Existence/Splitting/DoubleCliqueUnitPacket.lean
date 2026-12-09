import Multiflow.Model.Duality.DoubleCliquePrice

/-! Assign equal weight to a list of physical terminal paths. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

noncomputable def unitStock (k : ℕ) (R : List (Route G)) : Stock G :=
  R.map (fun p => (p, (1 : ℝ) / k))

theorem unitStock_load (k : ℕ) (R : List (Route G)) (e : Fin G.nE) :
    load (unitStock k R) e ≤ (((R.flatMap Route.steps).map Prod.fst).count e : ℝ) / k := by
  induction R with
  | nil => simp [unitStock, load]
  | cons p R ih =>
    have one : (if p.uses e then (1 : ℝ) / k else 0) ≤
        ((p.steps.map Prod.fst).count e : ℝ) / k := by
      by_cases he : p.uses e = true
      · rw [if_pos he]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast List.count_pos_iff.mpr (List.contains_iff_mem.mp he)
      · rw [if_neg he]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    change (if p.uses e then (1 : ℝ) / k else 0) + load (unitStock k R) e ≤ _
    simpa [List.count_append, add_div] using add_le_add one ih

theorem unitStock_value (k : ℕ) (R : List (Route G)) :
    value (unitStock k R) = ((R.map (fun p => dist p.src p.dst)).sum : ℕ) / (k : ℝ) := by
  induction R with
  | nil => simp [unitStock, value]
  | cons p R ih =>
    change (dist p.src p.dst : ℝ) * (1 / k) + value (unitStock k R) = _
    simp [ih, div_eq_mul_inv, add_mul]

section Packet
variable {k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ)
    (R : List (Route G)) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (cap : ∀ e, ((R.flatMap Route.steps).map Prod.fst).count e ≤ k * c e)
    (score : (k : ℝ) * dualCost G c l ≤ ((R.map (fun p => dist p.src p.dst)).sum : ℕ))

include hk adm cap score

/-- Equal packet weights attain the advertised dual value on the requested grid. -/
theorem unitPacket_tight :
    Optimal G c (unitStock k R) ∧ OnGrid k (unitStock k R) ∧
      value (unitStock k R) = dualCost G c l := by
  have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have fit : Feasible G c (unitStock k R) := by
    constructor
    · intro a ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact (one_div_pos.mpr pos).le
    · intro e
      apply (unitStock_load k R e).trans
      apply (div_le_iff₀ pos).mpr
      rw [mul_comm]
      exact_mod_cast cap e
  have attain : value (unitStock k R) = dualCost G c l := by
    apply (weakDuality adm fit).antisymm
    rw [unitStock_value, le_div_iff₀ pos, mul_comm]
    exact score
  refine ⟨⟨fit, fun H hH => (weakDuality adm hH).trans_eq attain.symm⟩, ?_, attain⟩
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨1, by simp [pos.ne']⟩

/-- Each path receives exactly one unit on the requested grid. Counting
the physical traversals and attaining the dual bound suffice for optimality. -/
theorem gridOpt_of_unitPacket : GridOpt G c k := by
  obtain ⟨opt, grid, _⟩ := unitPacket_tight hk c R l adm cap score
  exact ⟨_, opt, grid⟩

end Packet

end Multiflow.DoubleClique.Sewing
