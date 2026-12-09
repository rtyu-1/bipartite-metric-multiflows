import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Active rows of a singleton finite affine system, and the incidence
count for the two balance nodes into which a zero island can split. -/
namespace Multiflow.IslandBalance
open Finset BigOperators

variable {E R I : Type*} [Fintype E]

/-- A sufficiently small positive step simultaneously respects finitely
many strict slacks. The slope may have either sign. -/
theorem small_step {J : Type*} (s : Finset J) (a b : J → ℝ)
    (pos : ∀ j ∈ s, 0 < a j) :
    ∃ t : ℝ, 0 < t ∧ ∀ u, 0 ≤ u → u ≤ t → ∀ j ∈ s, 0 ≤ a j + u * b j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht, hs⟩ := ih (fun j h => pos _ (mem_insert_of_mem h))
    have ha := pos i (mem_insert_self _ _)
    by_cases hb : 0 ≤ b i
    · refine ⟨t, ht, fun u hu hut j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | h
      · exact add_nonneg ha.le (mul_nonneg hu hb)
      · exact hs _ hu hut j h
    · have hn : 0 < -b i := by linarith
      refine ⟨min t (a i / -b i), lt_min ht (div_pos ha hn), fun u hu hut j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | h
      · have bound := (le_div_iff₀ hn).mp (hut.trans (min_le_right _ _))
        linarith
      · exact hs _ hu (hut.trans (min_le_left _ _)) j h

/-- The directions killed by all tight inequalities of a singleton
polyhedron are zero. This includes the two bounding inequalities for
each coordinate when working inside a box. -/
theorem singleton_active [Fintype I] (A : Matrix I E ℝ) (b : I → ℝ) (x : E → ℝ)
    (feas : ∀ i, b i ≤ A.mulVec x i)
    (unique : ∀ y, (∀ i, b i ≤ A.mulVec y i) → y = x)
    (z : E → ℝ) (active : ∀ i, b i = A.mulVec x i → A.mulVec z i = 0) : z = 0 := by
  classical
  let S := univ.filter fun i => b i < A.mulVec x i
  obtain ⟨t, ht, bounds⟩ := small_step S (fun i => A.mulVec x i - b i) (A.mulVec z)
    (fun i h => sub_pos.mpr (mem_filter.mp h).2)
  let y : E → ℝ := x + t • z
  have hy : A.mulVec y = A.mulVec x + t • A.mulVec z := by
    change A.mulVecLin (x + t • z) = _
    rw [map_add, map_smul]
    rfl
  have he := unique y (fun i => by
    rw [hy]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases (feas i).eq_or_lt with hi | hi
    · simp [active i hi, hi]
    · have h := bounds t ht.le le_rfl i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      linarith)
  funext e
  have hh := congrFun he e
  change x e + t * z e = x e at hh
  change z e = 0
  exact (mul_eq_zero.mp (by linarith : t * z e = 0)).resolve_left ht.ne'

/-- If the active normals annihilate every direction killed by the
displayed balance rows, the latter have full column rank. -/
theorem card_bound [Fintype I] [Fintype R] (A : Matrix I E ℝ) (b : I → ℝ)
    (x : E → ℝ) (feas : ∀ i, b i ≤ A.mulVec x i)
    (unique : ∀ y, (∀ i, b i ≤ A.mulVec y i) → y = x) (B : Matrix R E ℝ)
    (generate : ∀ z, B.mulVec z = 0 → ∀ i, b i = A.mulVec x i → A.mulVec z i = 0) :
    Fintype.card E ≤ Fintype.card R := by
  have inj : Function.Injective B.mulVecLin := by
    intro u v he
    have hd : B.mulVec (u-v) = 0 := by
      change B.mulVecLin (u-v) = 0
      rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (singleton_active A b x feas unique (u-v) (generate _ hd))
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective inj

private theorem exact_of_sum_eq {J : Type*} [Fintype J] {f g : J → ℕ}
    (le : ∀ j, f j ≤ g j) (h : ∑ j, f j = ∑ j, g j) : ∀ j, f j = g j :=
  fun j => (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp h j (mem_univ _)

/-- Counting occurrences in the signed incidence array forces both row
and column degree two. The argument counts physical parallel tags as
distinct columns. -/
theorem degree_two [Fintype R] (hit : R → E → ℕ)
    (row : ∀ r, 2 ≤ ∑ e, hit r e) (col : ∀ e, ∑ r, hit r e ≤ 2)
    (rank : Fintype.card E ≤ Fintype.card R) :
    (∀ r, ∑ e, hit r e = 2) ∧ (∀ e, ∑ r, hit r e = 2) := by
  have hlo := sum_le_sum (s := univ) (fun r _ => row r)
  have hhi := sum_le_sum (s := univ) (fun e _ => col e)
  have comm := sum_comm (s := (univ : Finset R)) (t := (univ : Finset E)) (f := hit)
  simp only [sum_const,card_univ,smul_eq_mul] at hlo hhi
  have bounds : (∑ r, ∑ e, hit r e) = Fintype.card R * 2 ∧
      (∑ e, ∑ r, hit r e) = Fintype.card E * 2 := by omega
  constructor
  · have := exact_of_sum_eq row (by simpa using bounds.1.symm)
    exact fun r => (this r).symm
  · exact exact_of_sum_eq col (by simpa using bounds.2)

/-- Projecting the two regular balance nodes to their real islands
gives even physical degree. `partition` specifies the two actual
endpoints of each tag; an island may receive any number of rows. -/
theorem island_even [Fintype R] [DecidableEq I] (hit : R → E → ℕ)
    (island : R → I) (ends : E → I × I) (row : ∀ r, 2 ≤ ∑ e, hit r e)
    (col : ∀ e, ∑ r, hit r e ≤ 2) (rank : Fintype.card E ≤ Fintype.card R)
    (physical : ∀ i e, (∑ r, if island r = i then hit r e else 0) ≤
      (if (ends e).1 = i then 1 else 0) + (if (ends e).2 = i then 1 else 0))
    [Fintype I] (i : I) :
    (∑ e, ((if (ends e).1 = i then 1 else 0) + (if (ends e).2 = i then 1 else 0))) =
      2 * (univ.filter fun r => island r = i).card := by
  classical
  obtain ⟨hr,hc⟩ := degree_two hit row col rank
  have all (e : E) := exact_of_sum_eq (fun j => physical j e) (by
    rw [sum_comm]
    simpa [sum_add_distrib, eq_comm] using hc e)
  calc
    _ = ∑ e, ∑ r, if island r = i then hit r e else 0 :=
      sum_congr rfl (fun e _ => (all e i).symm)
    _ = _ := by
      rw [sum_comm]
      have each (r : R) : (∑ e, if island r = i then hit r e else 0) =
          if island r = i then 2 else 0 := by
        by_cases h : island r = i <;> simp [h,hr]
      simp_rw [each]
      rw [← Finset.sum_filter]
      simp [mul_comm]

/-- An integral equation with one surviving coefficient of absolute value one
would make the only participating tag integral. All nonzero balance rows
at an all-noninteger solution therefore have at least two tags. -/
theorem support_two (a : E → ℝ) (unit : ∀ e, a e = 0 ∨ a e = 1 ∨ a e = -1)
    (x : E → ℝ) (noninteger : ∀ e (n : ℤ), x e ≠ n) (n : ℤ)
    (sol : ∑ e, a e * x e = n) (nonzero : ∃ e, a e ≠ 0) :
    2 ≤ (univ.filter fun e => a e ≠ 0).card := by
  classical
  let S := univ.filter fun e => a e ≠ 0
  change 2 ≤ S.card
  have pos : 0 < S.card := by
    obtain ⟨e,he⟩ := nonzero
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  by_contra h
  have one : S.card = 1 := by omega
  obtain ⟨e,hs⟩ := card_eq_one.mp one
  have entry : a e ≠ 0 := (mem_filter.mp (show e ∈ S by rw [hs]; simp)).2
  have only (j) (hj : j ≠ e) : a j = 0 := by
    by_contra ne
    have hmem : j ∈ S := mem_filter.mpr ⟨mem_univ _,ne⟩
    rw [hs,mem_singleton] at hmem
    exact hj hmem
  have se : ∑ j, a j * x j = a e * x e := sum_eq_single e
    (fun j _ hj => by rw [only j hj,zero_mul]) (by simp)
  rw [se] at sol
  rcases unit e with hz | hp | hn
  · exact entry hz
  · exact noninteger e n (by simpa [hp] using sol)
  · apply noninteger e (-n)
    push_cast
    rw [hn] at sol
    linarith

/-- Replacing two signed rows by their half-sum and half-difference
partitions their columns, since both coefficients on each column are
units. Congruent right sides ensure integral constants after splitting. -/
theorem split_rows (a b : E → ℝ) (x : E → ℝ) (m n : ℤ)
    (ua : ∀ e, a e = 1 ∨ a e = -1) (ub : ∀ e, b e = 1 ∨ b e = -1)
    (ha : ∑ e, a e * x e = m) (hb : ∑ e, b e * x e = n) (par : m % 2 = n % 2) :
    (∑ e, (if a e = b e then a e else 0) * x e = ((m+n)/2 : ℤ)) ∧
    (∑ e, (if a e = b e then 0 else a e) * x e = ((m-n)/2 : ℤ)) := by
  classical
  have left (e) : 2*((if a e = b e then a e else 0) * x e) =
      a e * x e + b e * x e := by
    rcases ua e with h|h <;> rcases ub e with k|k <;> norm_num [h,k] <;> ring
  have right (e) : 2*((if a e = b e then 0 else a e) * x e) =
      a e * x e - b e * x e := by
    rcases ua e with h|h <;> rcases ub e with k|k <;> norm_num [h,k] <;> ring
  have ls := sum_congr (s₁ := (univ : Finset E)) rfl (fun e _ => left e)
  have rs := sum_congr (s₁ := (univ : Finset E)) rfl (fun e _ => right e)
  rw [←mul_sum,sum_add_distrib,ha,hb] at ls
  rw [←mul_sum,sum_sub_distrib,ha,hb] at rs
  have li : 2*((m+n)/2) = m+n := by omega
  have ri : 2*((m-n)/2) = m-n := by omega
  have lc : (2:ℝ) * (((m+n)/2 : ℤ) : ℝ) = m+n := by exact_mod_cast li
  have rc : (2:ℝ) * (((m-n)/2 : ℤ) : ℝ) = m-n := by exact_mod_cast ri
  constructor <;> linarith

end Multiflow.IslandBalance
