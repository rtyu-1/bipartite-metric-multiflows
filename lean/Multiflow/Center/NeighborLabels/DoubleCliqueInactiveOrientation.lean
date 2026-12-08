import Multiflow.Model.Networks.Transshipment
import Mathlib.Data.Fintype.BigOperators

/-! Orient a finite two-regular multigraph one edge in, one edge out
at each vertex. Both endpoint assignments are bijections on actual
edge identifiers. -/
namespace Karzanov.DoubleClique.CanonicalCuts
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def Ends (l r : E → V) (e : E) (u v : V) : Prop :=
  (u = l e ∧ v = r e) ∨ (u = r e ∧ v = l e)

theorem Ends.symm {l r : E → V} {e : E} {u v : V} (h : Ends l r e u v) : Ends l r e v u :=
  h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm)

/-- One outgoing and one incoming incidence at every vertex, derived
from the two-incidence condition without choosing an oriented cycle. -/
theorem orient_inactive (l r : E → V)
    (deg : ∀ v, (∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0))) = (2:ℕ)) :
    ∃ tail head : E ≃ V, ∀ e, Ends l r e (tail e) (head e) := by
  classical
  have count (X : Finset V) : (∑ e, ((if l e ∈ X then 1 else 0) +
      (if r e ∈ X then 1 else 0))) = 2*X.card := by
    calc
      _ = ∑ e, ∑ v ∈ X, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0)) := by
        simp [Finset.sum_add_distrib]
      _ = _ := by rw [Finset.sum_comm]; simp [deg,Nat.mul_comm]
  have total : Fintype.card E = Fintype.card V := by
    have hi := count Finset.univ
    simp at hi
    omega
  have room (X : Finset V) :
      (Finset.univ.filter (fun e => l e ∈ X ∧ r e ∈ X)).card ≤
        (Finset.univ.filter (fun v => id v ∈ X)).card := by
    have twice : 2*(Finset.univ.filter (fun e => l e ∈ X ∧ r e ∈ X)).card ≤ 2*X.card := by
      rw [← count,Finset.card_filter,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      by_cases a : l e ∈ X <;> by_cases b : r e ∈ X <;> simp [a,b]
    have same : Finset.univ.filter (fun v => id v ∈ X) = X := by ext; simp
    rw [same]
    omega
  obtain ⟨tail,edgeTail⟩ := Karzanov.ThreeTerminal.orientToSlots l r id total room
  let head (e : E) := if tail e = l e then r e else l e
  have ends (e) : Ends l r e (tail e) (head e) := by
    by_cases h : tail e = l e
    · exact Or.inl ⟨h,if_pos h⟩
    · exact Or.inr ⟨(edgeTail e).resolve_left h,if_neg h⟩
  have incoming (v) : (∑ e, if head e = v then 1 else 0) = (1:ℕ) := by
    have orientations (e) : ((if tail e = v then 1 else 0) + (if head e = v then 1 else 0) : ℕ) =
        (if l e = v then 1 else 0) + (if r e = v then 1 else 0) := by
      rcases ends e with p | p <;> simp [p.1,p.2,Nat.add_comm]
    have acc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => orientations e)
    have uniqueTail : (∑ e, if tail e = v then 1 else 0) = (1:ℕ) :=
      (Equiv.sum_comp tail (fun z => if z = v then (1:ℕ) else 0)).trans (by simp)
    rw [deg,Finset.sum_add_distrib,uniqueTail] at acc
    omega
  have onto : Function.Surjective head := by
    intro v
    by_contra! miss
    have one := incoming v
    simp [miss] at one
  exact ⟨tail,Equiv.ofBijective head ((Fintype.bijective_iff_surjective_and_card head).mpr ⟨onto,total⟩),ends⟩

end Karzanov.DoubleClique.CanonicalCuts
