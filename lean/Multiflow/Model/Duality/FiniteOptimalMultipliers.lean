import Multiflow.Model.Duality.FiniteStrictAlternative
import Multiflow.Existence.Reassembly.IslandBalance
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Field

/-! Active multipliers for a finite real linear program with a strictly
feasible point. The proof uses an improving direction on inactive rows
only for a sufficiently small positive step. -/
namespace Multiflow.LinearProgramming
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def dot (u v : J → ℝ) := ∑ j, u j*v j

theorem optimal_multipliers (A : I → J → ℝ) (b : I → ℝ) (c x : J → ℝ)
    (feas : ∀ i, b i ≤ dot (A i) x) (strict : ∃ z, ∀ i, b i < dot (A i) z)
    (optimal : ∀ z, (∀ i, b i ≤ dot (A i) z) → dot c x ≤ dot c z) :
    ∃ μ : I → ℝ, (∀ i, 0≤μ i) ∧ (∀ i, μ i≠0 → b i=dot (A i) x) ∧
      ∀ j, (∑ i, μ i*A i j)=c j := by
  classical
  let active i := b i=dot (A i) x
  let K := {i // active i}
  let row : Option K → J → ℝ := fun k => k.elim (fun j => -c j) (fun i => A i.val)
  have shift (k z : J → ℝ) (t : ℝ) : dot k (fun j => x j+t*z j)=dot k x+t*dot k z := by
    simp only [dot,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have no : ¬∃ d, ∀ i, 0<dot (row i) d := by
    rintro ⟨d,improves⟩
    let S := univ.filter fun i => ¬active i
    obtain ⟨t,tp,step⟩ := IslandBalance.small_step S (fun i => dot (A i) x-b i) (fun i => dot (A i) d)
      (fun i hi => sub_pos.mpr ((feas i).lt_of_ne (mem_filter.mp hi).2))
    have feasible (i) : b i ≤ dot (A i) (fun j => x j+t*d j) := by
      rw [shift]
      by_cases h : active i
      · exact (show b i=dot (A i) x from h).le.trans (le_add_of_nonneg_right (mul_nonneg tp.le (improves (some ⟨i,h⟩)).le))
      · linarith only [step t tp.le le_rfl i (mem_filter.mpr ⟨mem_univ _,h⟩)]
    have hopt := optimal _ feasible
    rw [shift] at hopt
    have dec := improves none
    change 0<∑ j, -c j*d j at dec
    simp only [neg_mul,sum_neg_distrib] at dec
    change 0 < -dot c d at dec
    linarith only [mul_neg_of_pos_of_neg tp (neg_pos.mp dec),hopt]
  obtain ⟨u,nn,total,columns⟩ := finite_strict_alternative row no
  obtain ⟨z,sz⟩ := strict
  let h (j) := z j-x j
  have inc (i : K) : 0<dot (A i.val) h := by
    simp only [dot,h,mul_sub,sum_sub_distrib]
    apply sub_pos.mpr
    exact (show b i.val=dot (A i.val) x from i.property).symm.trans_lt (sz i.val)
  have positive : 0<u none := by
    apply lt_of_le_of_ne (nn none)
    intro zero
    have noneZero := zero.symm
    have flat : ∑ i, u i*dot (row i) h=0 := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      simp_rw [←mul_assoc,←sum_mul,columns,zero_mul,sum_const_zero]
    rw [Fintype.sum_option,noneZero,zero_mul,zero_add] at flat
    have each := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun (i : K) _ => mul_nonneg (nn (some i)) (inc i).le)).mp flat
    have dead (i : K) : u (some i)=0 := (mul_eq_zero.mp (each i (mem_univ i))).resolve_right (inc i).ne'
    rw [Fintype.sum_option,noneZero] at total
    simp [dead] at total
  let weight (i : I) := if hi : active i then u (some ⟨i,hi⟩) else 0
  have decomp (q : I → ℝ) : (∑ i, weight i*q i)=∑ i : K, u (some i)*q i.val := by
    rw [←Fintype.sum_subtype_add_sum_subtype active (fun i => weight i*q i)]
    have on (i : K) : weight i.val=u (some i) := dif_pos i.property
    have off (i : {i // ¬active i}) : weight i.val=0 := dif_neg i.property
    simp only [on,off,zero_mul,sum_const_zero,add_zero]
    congr 1
  refine ⟨fun i => weight i/u none,?_,?_,?_⟩
  · intro i
    apply div_nonneg _ positive.le
    unfold weight
    split <;> first | exact nn _ | exact le_rfl
  · intro i nonzero
    by_cases hi : active i
    · exact hi
    · exact (nonzero (by simp only [weight,dif_neg hi,zero_div])).elim
  · intro j
    have col := columns j
    rw [Fintype.sum_option] at col
    change u none * -c j + (∑ i : K, u (some i)*A i.val j)=0 at col
    simp_rw [div_mul_eq_mul_div,←sum_div]
    rw [decomp]
    exact (div_eq_iff positive.ne').mpr (by linarith only [col])

end Multiflow.LinearProgramming
