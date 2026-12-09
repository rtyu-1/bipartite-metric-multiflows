import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small-side lower bounds for the complete-bipartite metric

These path LPs use one variable per unordered pair of nonisolated terminal
leaves. In a tree each such pair has a unique path. The bridge LP includes
both nonlocal cross pairs, even though they vanish at every optimum.
-/

namespace Multiflow.DoubleClique.SmallWitness

/-- The three paths of the unit three-leaf star, with all leaves in one part. -/
structure Star where
  ab : ℝ
  bc : ℝ
  ca : ℝ

def Star.Feasible (f : Star) : Prop :=
  0 ≤ f.ab ∧ 0 ≤ f.bc ∧ 0 ≤ f.ca ∧
    f.ab + f.ca ≤ 1 ∧ f.ab + f.bc ≤ 1 ∧ f.bc + f.ca ≤ 1

def Star.reward (f : Star) : ℝ := 2 * (f.ab + f.bc + f.ca)

noncomputable def Star.half : Star := ⟨1/2, 1/2, 1/2⟩

theorem Star.half_feasible : Star.half.Feasible := by
  norm_num [Star.half, Star.Feasible]

theorem Star.half_value : Star.half.reward = 3 := by
  norm_num [Star.half, Star.reward]

theorem Star.value_le {f : Star} (hf : f.Feasible) : f.reward ≤ 3 := by
  rcases hf with ⟨_, _, _, ha, hb, hc⟩
  unfold reward
  linarith

theorem Star.unique_at_optimum {f : Star} (hf : f.Feasible) (h : 3 ≤ f.reward) :
    f = Star.half := by
  obtain ⟨ab, bc, ca⟩ := f
  rcases hf with ⟨_, _, _, ha, hb, hc⟩
  change ab + ca ≤ 1 at ha
  change ab + bc ≤ 1 at hb
  change bc + ca ≤ 1 at hc
  change 3 ≤ 2 * (ab + bc + ca) at h
  have hab : ab = 1/2 := by linarith
  have hbc : bc = 1/2 := by linarith
  have hca : ca = 1/2 := by linarith
  rw [hab, hbc, hca]
  rfl

/-- Two adjacent branch vertices have one leaf of each color each. The first
two paths stay local. The last four traverse the bridge. -/
structure Bridge where
  localL : ℝ
  localR : ℝ
  colorA : ℝ
  colorB : ℝ
  crossAB : ℝ
  crossBA : ℝ

def Bridge.Feasible (f : Bridge) : Prop :=
  0 ≤ f.localL ∧ 0 ≤ f.localR ∧ 0 ≤ f.colorA ∧ 0 ≤ f.colorB ∧
    0 ≤ f.crossAB ∧ 0 ≤ f.crossBA ∧
    f.localL + f.colorA + f.crossAB ≤ 1 ∧
    f.localL + f.colorB + f.crossBA ≤ 1 ∧
    f.localR + f.colorA + f.crossBA ≤ 1 ∧
    f.localR + f.colorB + f.crossAB ≤ 1 ∧
    f.colorA + f.colorB + f.crossAB + f.crossBA ≤ 1

def Bridge.reward (f : Bridge) : ℝ :=
  f.localL + f.localR + 2 * (f.colorA + f.colorB) + f.crossAB + f.crossBA

noncomputable def Bridge.half : Bridge := ⟨1/2, 1/2, 1/2, 1/2, 0, 0⟩

theorem Bridge.half_feasible : Bridge.half.Feasible := by
  norm_num [Bridge.half, Bridge.Feasible]

theorem Bridge.half_value : Bridge.half.reward = 3 := by
  norm_num [Bridge.half, Bridge.reward]

theorem Bridge.value_le {f : Bridge} (hf : f.Feasible) : f.reward ≤ 3 := by
  rcases hf with ⟨_, _, _, _, huv, hvu, aL, bL, aR, bR, hbridge⟩
  unfold reward
  linarith

theorem Bridge.unique_at_optimum {f : Bridge} (hf : f.Feasible) (h : 3 ≤ f.reward) :
    f = Bridge.half := by
  obtain ⟨x, y, a, b, u, v⟩ := f
  rcases hf with ⟨_, _, _, _, hu, hv, aL, bL, aR, bR, hb⟩
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change x + a + u ≤ 1 at aL
  change x + b + v ≤ 1 at bL
  change y + a + v ≤ 1 at aR
  change y + b + u ≤ 1 at bR
  change a + b + u + v ≤ 1 at hb
  change 3 ≤ x + y + 2 * (a + b) + u + v at h
  have hu0 : u = 0 := by linarith
  have hv0 : v = 0 := by linarith
  have ha : a = 1/2 := by linarith
  have hb' : b = 1/2 := by linarith
  have hx : x = 1/2 := by linarith
  have hy : y = 1/2 := by linarith
  rw [hx, hy, ha, hb', hu0, hv0]
  rfl

/-- At weight one half, a path-grid certificate forces an even denominator. -/
theorem two_dvd_of_half_numerator {k t : ℕ} (ht : (k : ℝ) * (1/2) = t) :
    2 ∣ k := by
  refine ⟨t, ?_⟩
  have hr : (k : ℝ) = 2 * (t : ℝ) := by linarith
  exact_mod_cast hr

theorem Star.even_denominator {f : Star} {k t : ℕ} (hf : f.Feasible)
    (h : 3 ≤ f.reward) (hgrid : (k : ℝ) * f.ab = t) : 2 ∣ k := by
  rw [Star.unique_at_optimum hf h] at hgrid
  exact two_dvd_of_half_numerator hgrid

theorem Bridge.even_denominator {f : Bridge} {k t : ℕ} (hf : f.Feasible)
    (h : 3 ≤ f.reward) (hgrid : (k : ℝ) * f.localL = t) : 2 ∣ k := by
  rw [Bridge.unique_at_optimum hf h] at hgrid
  exact two_dvd_of_half_numerator hgrid

end Multiflow.DoubleClique.SmallWitness
