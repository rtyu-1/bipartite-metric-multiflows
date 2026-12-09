import Multiflow.Model.Networks.Transshipment
import Mathlib.Data.Finset.Max

/-! A minimum separating shore and a parity-preserving maximum signed flow
on an integral undirected network with two exceptional vertices. -/
namespace Multiflow.ThreeTerminal
open Finset

private theorem sum_mod_eq {I : Type*} (A : Finset I) (f g : I → ℤ)
    (same : ∀ x ∈ A, f x % 2 = g x % 2) : (∑ x ∈ A, f x) % 2 = (∑ x ∈ A, g x) % 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have he := same a (mem_insert_self _ _)
    have hr := ih (fun x hx => same x (mem_insert_of_mem hx))
    omega

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
private theorem degree_boundary_mod (l r : E → V) (c : E → ℕ) (X : Finset V) :
    (∑ z ∈ X, weightedDegree l r c z) % 2 = weightedBoundary l r c X % 2 := by
  classical
  unfold weightedDegree weightedBoundary
  rw [sum_comm]
  apply sum_mod_eq
  intro e _
  rw [sum_add_distrib]
  by_cases hl : l e ∈ X <;> by_cases hr : r e ∈ X <;> simp [hl,hr]
  omega

private theorem boundary_compl (l r : E → V) (c : E → ℕ) (X : Finset V) :
    weightedBoundary l r c Xᶜ = weightedBoundary l r c X := by
  classical
  apply sum_congr rfl
  intro e _
  by_cases hl : l e ∈ X <;> by_cases hr : r e ∈ X <;> simp [hl,hr]

theorem two_terminal_parity_flow (l r : E → V) (c : E → ℕ) (u v : V) (ne : u ≠ v)
    (even : ∀ x, x ≠ u → x ≠ v → weightedDegree l r c x % 2 = 0) :
    ∃ (X : Finset V) (j : E → ℤ), u ∈ X ∧ v ∉ X ∧
      (∀ e, |j e| ≤ (c e : ℤ) ∧ j e % 2 = (c e : ℤ) % 2) ∧
      ∀ z, divergence l r j z =
        (if z = u then weightedBoundary l r c X else 0) -
        (if z = v then weightedBoundary l r c X else 0) := by
  classical
  let cut := weightedBoundary l r c
  let shores := univ.filter (fun X : Finset V => u ∈ X ∧ v ∉ X)
  obtain ⟨X,hX,hmin⟩ := shores.exists_min_image cut ⟨{u},by simp [shores,ne.symm]⟩
  obtain ⟨hu,hv⟩ := (mem_filter.mp hX).2
  let b (z : V) := (if z=u then cut X else 0)-(if z=v then cut X else 0)
  have balance (Y : Finset V) : ∑ z ∈ Y, b z = (if u∈Y then cut X else 0)-(if v∈Y then cut X else 0) := by
    simp [b,sum_sub_distrib,eq_comm]
  have nonneg (Y : Finset V) : 0 ≤ cut Y := by
    apply sum_nonneg
    intro e _
    split <;> simp
  have parity (a b : V) (Y : Finset V) (ha : a∈Y) (hb : b∉Y)
      (ex : ∀ z, z≠a → z≠b → weightedDegree l r c z % 2=0) :
      weightedDegree l r c a % 2 = cut Y % 2 := by
    have z := sum_mod_eq Y (weightedDegree l r c) (fun z => if a=z then weightedDegree l r c a else 0)
      (fun z hz => by
        by_cases h : a=z
        · simp [h]
        · simpa [h] using ex z (Ne.symm h) (fun eq => hb (eq ▸ hz)))
    rw [← degree_boundary_mod, z]
    simp [ha]
  have pu := parity u v X hu hv even
  have pv := parity v u Xᶜ (mem_compl.mpr hv) (by simpa using hu) (fun z hz hu' => even z hu' hz)
  change _=weightedBoundary l r c Xᶜ % 2 at pv
  rw [boundary_compl] at pv
  change _=cut X % 2 at pv
  have divEven (z : V) : (weightedDegree l r c z+b z)%2=0 := by
    by_cases h : z=u
    · subst z
      simp [b,ne]
      omega
    by_cases k : z=v
    · subst z
      simp [b,ne.symm]
      omega
    simpa [b,h,k] using even z h k
  have bound (Y : Finset V) : |∑ z ∈ Y, b z| ≤ cut Y := by
    rw [balance]
    by_cases a : u∈Y <;> by_cases b : v∈Y
    · simp [a,b,nonneg]
    · simpa [a,b,abs_of_nonneg (nonneg X)] using hmin Y (by simp [shores,a,b])
    · have q := hmin Yᶜ (by simp [shores,a,b])
      change _ ≤ weightedBoundary l r c Yᶜ at q
      rw [boundary_compl] at q
      simpa [a,b,abs_of_nonneg (nonneg X)] using q
    · simp [a,b,nonneg]
  obtain ⟨j,hj,hd⟩ := signedTransshipment l r c b (by rw [balance]; simp) divEven bound
  exact ⟨X,j,hu,hv,hj,hd⟩
end Multiflow.ThreeTerminal
