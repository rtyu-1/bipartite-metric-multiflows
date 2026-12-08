import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineArcs

/-! Collapse like-valued terminals for a binary potential. The compressed
incidence convention is reversed so that the divergence at the marked
terminal is precisely the original gradient objective. -/
namespace Multiflow.DoubleClique.LineFlow
noncomputable section
open scoped Classical
open Finset Multiflow.ThreeTerminal
open private ordinary_zero inflow gradient_sum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineArcs
variable {n m : ℕ} (G : Network n m) (bits : Terminal n m → Bool)

def binaryNode (v : V G) : V G ⊕ Bool :=
  if h : ∃ t, v=G.terminal t then .inr (bits h.choose) else .inl v

theorem binaryNode_terminal (t : Terminal n m) : binaryNode G bits (G.terminal t)=.inr (bits t) := by
  have h : ∃ s, G.terminal t=G.terminal s := ⟨t,rfl⟩
  rw [binaryNode,dif_pos h]
  exact congrArg (fun i => Sum.inr (bits i)) (G.terminal_injective h.choose_spec).symm

def binaryPotential (v : V G) : ℝ := if binaryNode G bits v = .inr true then 1 else 0

@[simp] theorem binaryPotential_terminal (t : Terminal n m) :
    binaryPotential G bits (G.terminal t) = if bits t then 1 else 0 := by
  rw [binaryPotential,binaryNode_terminal]
  cases bits t <;> rfl

def binL (e : E G) := binaryNode G bits (G.edge e).2
def binR (e : E G) := binaryNode G bits (G.edge e).1

private theorem node_inl (u : V G) (ord : ∀ t, u ≠ G.terminal t) (v : V G) :
    binaryNode G bits v = .inl u ↔ v=u := by
  by_cases h : ∃ t, v=G.terminal t
  · obtain ⟨t,rfl⟩ := h
    simp [binaryNode_terminal,(ord t).symm]
  · simp [binaryNode,h]

private theorem no_inl (t : Terminal n m) (v : V G) : binaryNode G bits v ≠ .inl (G.terminal t) := by
  intro eq
  unfold binaryNode at eq
  split at eq
  · contradiction
  · have same := Sum.inl.inj eq
    rename_i off
    exact off ⟨t,same⟩

theorem bin_even (c : E G → ℕ) (eu : InnerEuler G c) (z : V G ⊕ Bool)
    (hi : z ≠ .inr true) (lo : z ≠ .inr false) : weightedDegree (binL G bits) (binR G bits) c z %2=0 := by
  cases z with
  | inr z => cases z <;> contradiction
  | inl v =>
    by_cases ord : ∀t,v ≠ G.terminal t
    · have eq : weightedDegree (binL G bits) (binR G bits) c (.inl v)=(degree G c v : ℤ) := by
        unfold weightedDegree degree binL binR
        simp only [node_inl G bits v ord,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
        apply sum_congr rfl
        intro e _; rw [add_comm]
      obtain ⟨k,hk⟩ := eu v ord
      rw [eq,hk,Nat.cast_add]; omega
    · push_neg at ord
      obtain ⟨t,rfl⟩ := ord
      simp [weightedDegree,binL,binR,no_inl G bits]

theorem bin_balance (j : E G → ℤ) (z : V G ⊕ Bool) :
    (∑ e, gradient G (fun u => if binaryNode G bits u=z then 1 else 0) e * (j e : ℝ)) =
      (divergence (binL G bits) (binR G bits) j z : ℝ) := by
  unfold divergence gradient binL binR
  push_cast
  apply sum_congr rfl
  intro e _
  by_cases l : binaryNode G bits (G.edge e).2=z <;> by_cases r : binaryNode G bits (G.edge e).1=z <;> simp [l,r]

theorem bin_conserved (j : E G → ℤ) (bal : ∀ v : V G, divergence (binL G bits) (binR G bits) j (.inl v) = 0) :
    Conserved G (fun e => (j e : ℝ)) := by
  intro v ord
  have eq := bin_balance G bits j (.inl v)
  rw [bal,Int.cast_zero] at eq
  simpa only [node_inl G bits v ord] using eq

theorem bin_cut_upper (c : E G → ℕ) (X : Finset (V G ⊕ Bool)) (hi : Sum.inr true ∈ X)
    (lo : Sum.inr false ∉ X) (x : E G → ℝ) (valid : ArcFeasible G c x) :
    (∑ e, gradient G (binaryPotential G bits) e * x e) ≤ (weightedBoundary (binL G bits) (binR G bits) c X : ℝ) := by
  let p (u : V G) : ℝ := if binaryNode G bits u∈X then 1 else 0
  have transfer : (∑ e, gradient G (binaryPotential G bits) e*x e) = ∑ e, gradient G p e*x e := by
    rw [gradient_sum,gradient_sum]
    apply sum_congr rfl
    intro v _
    by_cases ord : ∀t,v≠G.terminal t
    · simp [ordinary_zero valid.1 ord]
    · push_neg at ord
      obtain ⟨t,rfl⟩ := ord
      simp only [binaryPotential_terminal,p,binaryNode_terminal]
      cases bits t <;> simp [hi,lo]
  rw [transfer,weightedBoundary,Int.cast_sum]
  apply sum_le_sum
  intro e _
  have bounds := abs_le.mp (valid.2 e)
  by_cases a : binaryNode G bits (G.edge e).2∈X <;> by_cases b : binaryNode G bits (G.edge e).1∈X <;>
    simp_all only [binL,binR,p,gradient,if_true,if_false,iff_true,iff_false,true_iff,false_iff,
      not_true_eq_false,not_false_eq_true,Int.cast_ite,Int.cast_zero,Int.cast_natCast] <;> linarith

end
end Multiflow.DoubleClique.LineFlow
