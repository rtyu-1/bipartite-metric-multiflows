import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas

/-! Bit lengths in the path table returned on the original graph.
For the half- and quarter-integral grids, feasibility alone bounds a path
count by four times the capacity of any edge on that path. The same bound
holds for every partial load of that edge while summing path counts. -/

namespace Multiflow.DoubleClique.PathBitSize

open GeneratorAssembly RawPaths

variable {p q : ℕ} {G : Network p q}

/-- The checker counts load in integer multiples of the path grid. -/
private theorem loadUnits_le {k : ℕ} {c : Fin G.nE → ℕ} {rows : Counts G}
    (hk : 0 < k) (feasible : Feasible G c (interpret k rows)) (e : Fin G.nE) :
    loadUnits rows e ≤ k * c e := by
  have h := feasible.2 e
  rw [load_interpret, div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k), mul_comm] at h
  exact_mod_cast h

private theorem row_le_loadUnits {rows : Counts G} {r : Route G × ℕ}
    (mem : r ∈ rows) {e : Fin G.nE} (used : r.1.uses e) : r.2 ≤ loadUnits rows e := by
  induction rows with
  | nil => simp at mem
  | cons a as ih =>
    change r.2 ≤ (if a.1.uses e then a.2 else 0) + loadUnits as e
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [used]
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem sublist_loadUnits_le {part rows : Counts G} (sub : part.Sublist rows)
    (e : Fin G.nE) : loadUnits part e ≤ loadUnits rows e := by
  induction sub with
  | slnil => rfl
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons₂ a _ ih => exact Nat.add_le_add_left ih _

private theorem uses_some_edge (r : Route G) : ∃ e, r.uses e := by
  have path := r.walksTo
  cases h : r.steps with
  | nil =>
    rw [h] at path
    exact (r.distinct (G.terminal_injective path)).elim
  | cons s ss => exact ⟨s.1, by simp [Route.uses, h]⟩

/-- Reduction to lowest terms cannot increase either component of a
nonnegative fraction. The binary size uses the magnitude of the numerator. -/
private theorem reduced_le (a k : ℕ) (hk : 0 < k) :
    ((a : ℚ) / k).num.natAbs ≤ a ∧ ((a : ℚ) / k).den ≤ k := by
  let w : ℚ := (a : ℚ) / k
  have hrepr : w = Rat.divInt (a : ℤ) (k : ℤ) := by simp [w, Rat.divInt_eq_div]
  obtain ⟨factor, hnum, hden⟩ := Rat.num_den_mk (by exact_mod_cast hk.ne') hrepr
  have hn := congrArg Int.natAbs hnum
  have hd := congrArg Int.natAbs hden
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn hd
  have hf : 0 < factor.natAbs := by
    by_contra! hz
    have z : factor.natAbs = 0 := by omega
    rw [z, zero_mul] at hd
    omega
  change w.num.natAbs ≤ a ∧ w.den ≤ k
  exact ⟨(Nat.le_mul_of_pos_left _ hf).trans hn.ge,
    (Nat.le_mul_of_pos_left _ hf).trans hd.ge⟩

private theorem size_of_grid_count {a k C : ℕ} (grid : k ≤ 4) (bound : a ≤ k * C) :
    a.size ≤ C.size + 2 := by
  apply Nat.size_le.mpr
  calc
    a ≤ 4 * C := bound.trans (Nat.mul_le_mul_right C grid)
    _ < 4 * 2 ^ C.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self C) (by decide)
    _ = 2 ^ (C.size + 2) := by rw [pow_add]; simp [Nat.mul_comm]

/-- The integer counter, and both components of its rational value on the grid.
This applies even when a zero-weight row is retained. -/
private theorem grid_count_bits {a k C : ℕ} (hk : 0 < k) (grid : k ≤ 4)
    (bound : a ≤ k * C) :
    a.size ≤ C.size + 2 ∧
    ((a : ℚ) / k).num.natAbs.size ≤ C.size + 2 ∧
    ((a : ℚ) / k).den.size ≤ 3 := by
  have ha := size_of_grid_count grid bound
  obtain ⟨hn, hd⟩ := reduced_le a k hk
  have h4 : Nat.size 4 ≤ 3 := Nat.size_le.mpr (by decide)
  exact ⟨ha, (Nat.size_le_size hn).trans ha, (Nat.size_le_size (hd.trans grid)).trans h4⟩

/-- For each returned path there is an input edge on that path whose capacity
encoding bounds the stored multiplicity and the reduced rational path weight. -/
theorem row_bits {k : ℕ} {c : Fin G.nE → ℕ} {rows : Counts G}
    (hk : 0 < k) (grid : k ≤ 4) (feasible : Feasible G c (interpret k rows))
    {r : Route G × ℕ} (mem : r ∈ rows) :
    ∃ e, r.1.uses e ∧ r.2.size ≤ (c e).size + 2 ∧
      ((r.2 : ℚ) / k).num.natAbs.size ≤ (c e).size + 2 ∧
      ((r.2 : ℚ) / k).den.size ≤ 3 := by
  obtain ⟨e, used⟩ := uses_some_edge r.1
  exact ⟨e, used, grid_count_bits hk grid ((row_le_loadUnits mem used).trans
    (loadUnits_le hk feasible e))⟩

/-- Every partial sum of an edge's path counts has the same bit bound as the
completed load. The sublist formulation covers prefixes, suffixes, and rows
omitted because they do not use this edge. -/
theorem partial_load_bits {k : ℕ} {c : Fin G.nE → ℕ} {rows part : Counts G}
    (hk : 0 < k) (grid : k ≤ 4) (feasible : Feasible G c (interpret k rows))
    (sub : part.Sublist rows) (e : Fin G.nE) :
    let a := loadUnits part e
    a.size ≤ (c e).size + 2 ∧ ((a : ℚ) / k).num.natAbs.size ≤ (c e).size + 2 ∧
      ((a : ℚ) / k).den.size ≤ 3 :=
  grid_count_bits hk grid ((sublist_loadUnits_le sub e).trans (loadUnits_le hk feasible e))

/-- Per-edge capacity encoding, allowing one bit for zero or a separator. -/
def capacityBits (c : Fin G.nE → ℕ) : ℕ := ∑ e, (1 + (c e).size)

private theorem sum_capacity_size (c : Fin G.nE → ℕ) :
    (∑ e, c e).size ≤ capacityBits c := by
  have add (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
    apply Nat.size_le.mpr
    have hx := (Nat.lt_size_self x).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right x.size y.size))
    have hy := (Nat.lt_size_self y).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left y.size x.size))
    rw [pow_succ]
    omega
  have aux (s : Finset (Fin G.nE)) :
      (∑ e ∈ s, c e).size ≤ ∑ e ∈ s, (1 + (c e).size) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      simp only [Finset.sum_insert he]
      have h := add (c e) (∑ i ∈ s, c i)
      omega
  exact aux Finset.univ

/-- An individual path uses some physical edge and earns at most two units
of reward per unit of flow. Summing gives a bound independent of table length. -/
private theorem reward_le_load (rows : Counts G) :
    rewardUnits rows ≤ 2 * ∑ e, loadUnits rows e := by
  induction rows with
  | nil => simp [rewardUnits, loadUnits]
  | cons z zs ih =>
    let w (e : Fin G.nE) := if z.1.uses e then z.2 else 0
    obtain ⟨e, used⟩ := uses_some_edge z.1
    have one := Finset.single_le_sum (s := Finset.univ) (f := w)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ e)
    have wt : z.2 ≤ ∑ i, w i := by simpa only [w, used, if_true] using one
    have d : dist z.1.src z.1.dst ≤ 2 := by
      cases z.1.src <;> cases z.1.dst <;> simp [dist] <;> split <;> decide
    change dist z.1.src z.1.dst * z.2 + rewardUnits zs ≤
      2 * ∑ i, (w i + loadUnits zs i)
    rw [Finset.sum_add_distrib, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul d wt) ih

/-- The partial weighted objective in the output checker also has linear
bit length in the capacity input, even if many paths use different edges. -/
theorem partial_reward_bits {k : ℕ} {c : Fin G.nE → ℕ} {rows part : Counts G}
    (hk : 0 < k) (grid : k ≤ 4) (feasible : Feasible G c (interpret k rows))
    (sub : part.Sublist rows) :
    let a := rewardUnits part
    a.size ≤ capacityBits c + 3 ∧ ((a : ℚ) / k).num.natAbs.size ≤ capacityBits c + 3 ∧
      ((a : ℚ) / k).den.size ≤ 3 := by
  have fits (e : Fin G.nE) : loadUnits part e ≤ 4 * c e :=
    (sublist_loadUnits_le sub e).trans
      ((loadUnits_le hk feasible e).trans (Nat.mul_le_mul_right _ grid))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => fits e)
  rw [← Finset.mul_sum] at hs
  have h := (reward_le_load part).trans (Nat.mul_le_mul_left 2 hs)
  have numer : (rewardUnits part).size ≤ (∑ e, c e).size + 3 := by
    apply Nat.size_le.mpr
    have cap := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (∑ e, c e)) (by decide : 0 < 8)
    rw [pow_add]
    omega
  have ha : (rewardUnits part).size ≤ capacityBits c + 3 :=
    numer.trans (Nat.add_le_add_right (sum_capacity_size c) 3)
  obtain ⟨hn, hd⟩ := reduced_le (rewardUnits part) k hk
  have h4 : Nat.size 4 ≤ 3 := Nat.size_le.mpr (by decide)
  exact ⟨ha, (Nat.size_le_size hn).trans ha, (Nat.size_le_size (hd.trans grid)).trans h4⟩

end Multiflow.DoubleClique.PathBitSize
