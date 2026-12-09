import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Gordan's alternative for finitely many real rows. Projecting the
origin onto their convex hull either supplies a strictly positive
direction or expresses zero as a convex combination of the rows. -/
namespace Multiflow.LinearProgramming
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- If no direction has positive dot product against every row, a
nonnegative combination of total weight one vanishes in every column. -/
theorem finite_strict_alternative (A : I → J → ℝ)
    (no : ¬ ∃ x : J → ℝ, ∀ i, 0 < ∑ j, A i j*x j) :
    ∃ u : I → ℝ, (∀ i, 0≤u i) ∧ ∑ i, u i=1 ∧ ∀ j, ∑ i, u i*A i j=0 := by
  classical
  have ne : Nonempty I := by
    by_contra! h
    exact no ⟨0,fun i => (h ⟨i⟩).elim⟩
  let weights : Set (I → ℝ) := Set.Icc 0 1 ∩ {u | ∑ i, u i=1}
  have weights_iff (u : I → ℝ) : u∈weights ↔ (∀ i, 0≤u i) ∧ ∑ i, u i=1 := by
    constructor
    · intro h; exact ⟨h.1.1,h.2⟩
    · rintro ⟨p,h⟩
      exact ⟨⟨p,fun i => (single_le_sum (s:=univ) (fun i _ => p i) (mem_univ i)).trans_eq h⟩,h⟩
  let v (u : I → ℝ) (j : J) := ∑ i, u i*A i j
  let norm (x : J → ℝ) := ∑ j, (x j)^2
  have compact : IsCompact weights := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
  let corner (i : I) (k : I) : ℝ := if k=i then 1 else 0
  have vertex (i : I) : corner i∈weights := (weights_iff _).mpr ⟨by intro k; unfold corner; split <;> norm_num,by simp [corner]⟩
  have cont : Continuous (fun u => norm (v u)) := by
    apply continuous_finset_sum
    intro j _
    exact (continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)).pow 2
  obtain ⟨u,hu,minimal⟩ := compact.exists_isMinOn ⟨_,vertex ne.some⟩ cont.continuousOn
  obtain ⟨positive,total⟩ := (weights_iff _).mp hu
  let x := v u
  have support (i : I) : norm x ≤ ∑ j, A i j*x j := by
    let dir (j : J) := A i j-x j
    let slope := ∑ j, x j*dir j
    have linear : slope = (∑ j, A i j*x j)-norm x := by
      unfold slope dir norm
      rw [←sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    apply le_of_not_gt
    intro bad
    have neg : 0 < -slope := by linarith only [linear,bad]
    have sq : 0 ≤ norm dir := sum_nonneg fun j _ => sq_nonneg _
    let t := min 1 ((-slope)/(norm dir+1))
    have tp : 0<t := lt_min zero_lt_one (div_pos neg (by linarith only [sq]))
    have tl : t≤1 := min_le_left _ _
    have ts := (le_div_iff₀ (show 0<norm dir+1 by linarith only [sq])).mp
      (show t≤(-slope)/(norm dir+1) from min_le_right _ _)
    let w (k) := (1-t)*u k + t*corner i k
    have hw : w∈weights := (weights_iff _).mpr ⟨fun k => add_nonneg
      (mul_nonneg (sub_nonneg.mpr tl) (positive k)) (mul_nonneg tp.le (((weights_iff _).mp (vertex i)).1 k)),by
      simp only [w,sum_add_distrib,←mul_sum,total,((weights_iff _).mp (vertex i)).2]; ring⟩
    have mix (j) : v w j=x j+t*dir j := by
      have atCorner : ∑ k, corner i k*A k j = A i j := by simp [corner,ite_mul]
      simp only [v,w,add_mul,mul_assoc,sum_add_distrib,←mul_sum,atCorner]
      change (1-t)*x j+t*A i j=x j+t*dir j
      dsimp [dir]; ring
    have difference : norm (v w)=norm x+2*t*slope+t^2*norm dir := by
      unfold norm slope
      simp only [mul_sum,←sum_add_distrib,mix]
      exact sum_congr rfl fun _ _ => by ring
    have grows : 0 ≤ t*(2*slope+t*norm dir) := by
      have h := minimal hw
      change norm x ≤ norm (v w) at h
      rw [difference] at h
      linarith only [h]
    have sign := nonneg_of_mul_nonneg_right grows tp
    linarith only [neg,ts,sign,tp]
  have nonpos : norm x≤0 := le_of_not_gt (fun h => no ⟨x,fun i => h.trans_le (support i)⟩)
  refine ⟨u,positive,total,fun j => ?_⟩
  have small := single_le_sum (s:=univ) (f:=fun k => (x k)^2) (fun k _ => sq_nonneg _) (mem_univ j)
  change x j=0
  exact (sq_eq_zero_iff).mp ((small.trans nonpos).antisymm (sq_nonneg _))

end Multiflow.LinearProgramming
