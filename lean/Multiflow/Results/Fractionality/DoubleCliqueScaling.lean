import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Doubling all capacities makes every ordinary capacity-degree even. Optimal
stocks on the doubled network can be halved, preserving optimality against
every real stock on the original network. -/

namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

noncomputable def scale (a : ℝ) (F : Stock G) : Stock G :=
  F.map fun p => (p.1, a * p.2)

theorem load_scale (a : ℝ) (F : Stock G) (e : Fin G.nE) :
    load (scale a F) e = a * load F e := by
  induction F with
  | nil => simp [scale, load]
  | cons p ps ih =>
    rcases p with ⟨p,w⟩
    by_cases h : p.uses e = true <;>
      simpa [scale, load, h, mul_add] using ih

theorem value_scale (a : ℝ) (F : Stock G) :
    value (scale a F) = a * value F := by
  induction F with
  | nil => simp [scale, value]
  | cons p ps ih =>
    rcases p with ⟨p,w⟩
    change (dist p.src p.dst : ℝ) * (a * w) + value (scale a ps) =
      a * ((dist p.src p.dst : ℝ) * w + value ps)
    rw [ih]
    ring

private theorem scale_nonneg {F : Stock G} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ p ∈ F, 0 ≤ p.2) : ∀ p ∈ scale a F, 0 ≤ p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact mul_nonneg ha (h q hq)

def doubleCapacity (c : Fin G.nE → ℕ) (e : Fin G.nE) : ℕ := 2 * c e

theorem degree_doubleCapacity (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    degree G (doubleCapacity (G := G) c) v = 2 * degree G c v := by
  unfold degree
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : (G.edge e).1 = v <;> by_cases h₂ : (G.edge e).2 = v <;>
    simp [doubleCapacity, h₁, h₂, Nat.mul_add]

theorem innerEuler_doubleCapacity (c : Fin G.nE → ℕ) :
    InnerEuler G (doubleCapacity (G := G) c) := by
  intro v _
  exact ⟨degree G c v, by rw [degree_doubleCapacity, two_mul]⟩

theorem feasible_double {c : Fin G.nE → ℕ} {F : Stock G} (h : Feasible G c F) :
    Feasible G (doubleCapacity (G := G) c) (scale 2 F) := by
  refine ⟨scale_nonneg (by norm_num) h.1, fun e => ?_⟩
  rw [load_scale]
  simpa [doubleCapacity] using mul_le_mul_of_nonneg_left (h.2 e) (by norm_num : (0:ℝ) ≤ 2)

theorem feasible_half {c : Fin G.nE → ℕ} {F : Stock G}
    (h : Feasible G (doubleCapacity (G := G) c) F) : Feasible G c (scale (1/2) F) := by
  refine ⟨scale_nonneg (by norm_num) h.1, fun e => ?_⟩
  have hcap := h.2 e
  simp [doubleCapacity] at hcap
  rw [load_scale]
  linarith

theorem optimal_half {c : Fin G.nE → ℕ} {F : Stock G}
    (h : Optimal G (doubleCapacity (G := G) c) F) : Optimal G c (scale (1/2) F) := by
  refine ⟨feasible_half h.1, fun H hH => ?_⟩
  have hcmp := h.2 (scale 2 H) (feasible_double hH)
  rw [value_scale] at hcmp ⊢
  linarith

theorem onGrid_half {k : ℕ} {F : Stock G} (h : OnGrid k F) :
    OnGrid (2*k) (scale (1/2) F) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,hz⟩ := h q hq
  refine ⟨z, ?_⟩
  change ((2*k : ℕ) : ℝ) * ((1/2) * q.2) = _
  push_cast
  rw [← hz]
  ring

/-- Applies to every pair of positive sizes, including the small-side
integrality theorem. Neither LP attainment nor a separate scaling oracle is
needed: the selected doubled optimum itself is a witness. -/
theorem generalBound_of_eulerBound {k : ℕ} (h : EulerBound n m k) :
    GeneralBound n m (2*k) := by
  intro G c
  obtain ⟨F,hF,hk⟩ := h G _ (innerEuler_doubleCapacity c)
  exact ⟨scale (1/2) F, optimal_half hF, onGrid_half hk⟩

theorem quarter_of_euler_half (h : EulerBound n m 2) : GeneralBound n m 4 :=
  generalBound_of_eulerBound h

end Multiflow.DoubleClique
