import Multiflow.Model.Networks.DoubleCliqueModel

/-! A terminal partition on an inner Eulerian supply graph has a fixed
cost modulo two. Only the degrees of the true terminals in one bank
contribute. -/
namespace Multiflow.DoubleClique.Island.TwoSide
open Finset
variable {n m : ℕ}

private theorem sum_mod_congr {I : Type*} (s : Finset I) (f g : I → ℕ)
    (agree : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  rw [sum_nat_mod s 2 f, sum_nat_mod s 2 g]
  exact congrArg (· % 2) (sum_congr rfl agree)

private theorem edge_parity (s t : Terminal n m) (k : ℕ) :
    (dist s t * k) % 2 =
      ((if s.isRight then k else 0) + (if t.isRight then k else 0)) % 2 := by
  cases s <;> cases t <;> simp [dist, Sum.isRight] <;> split_ifs <;> omega

/-- Modulo two, a physical edge contributes its capacity whenever its
two labels are in opposite banks. In the degree sum of the right-bank
shore, every ordinary vertex contributes an even number. -/
theorem partition_cost_mod_two (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (t : Fin G.nV → Terminal n m) (pin : ∀ a, t (G.terminal a) = a) :
    (∑ e, dist (t (G.edge e).1) (t (G.edge e).2) * c e) % 2 =
      (∑ i : Fin m, degree G c (G.terminal (.inr i))) % 2 := by
  classical
  let U := univ.filter (fun v => (t v).isRight = true)
  let blue : Fin m ↪ Fin G.nV := ⟨fun i => G.terminal (.inr i),
    fun _ _ h => Sum.inr.inj (G.terminal_injective h)⟩
  let B := univ.map blue
  have included : B ⊆ U := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    simp [U,blue,pin]
  have incidence :
      (∑ v ∈ U, degree G c v) = ∑ e,
        ((if (t (G.edge e).1).isRight then c e else 0) +
         (if (t (G.edge e).2).isRight then c e else 0)) := by
    unfold degree
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    simp [sum_add_distrib,U]
  calc
    _ = (∑ v ∈ U, degree G c v) % 2 := by
      rw [incidence]
      exact sum_mod_congr univ _ _ (fun e _ => edge_parity _ _ _)
    _ = (∑ v ∈ U, if v ∈ B then degree G c v else 0) % 2 := by
      apply sum_mod_congr
      intro v hv
      by_cases h : v ∈ B
      · simp [h]
      · have ordinary : ∀ a, v ≠ G.terminal a := by
          rintro (i|i) rfl
          · simp [U,pin] at hv
          · exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        obtain ⟨k,hk⟩ := eu v ordinary
        rw [if_neg h,hk]
        omega
    _ = _ := by
      rw [← sum_filter]
      have eq : {v ∈ U | v ∈ B} = B := by ext v; simp [and_iff_right_of_imp (included (a := v))]
      rw [eq]
      simp [B,blue]
end Multiflow.DoubleClique.Island.TwoSide
