import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalShore
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingRecovery
import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents

/-! A physical realization of the final AAA/ABB structure. Arms,
active edges and cyclic ABB edges enumerate the actual unit edges. -/
namespace Multiflow.DoubleClique.CanonicalCuts
open Island CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m} {A B E : Type*}

abbrev PhysicalIndex (A B E : Type*) := (A ⊕ B) ⊕ E ⊕ B

structure Layout (G : Network n m) (A B E : Type*) [Fintype E] [DecidableEq A] [DecidableEq B] where
  site : (A ⊕ B) ↪ Fin G.nV
  ordinary : ∀ v, Ordinary G (site v)
  root : A ⊕ B → Terminal n m
  left : E → A ⊕ B
  right : E → A ⊕ B
  next : Equiv.Perm B
  edge : PhysicalIndex A B E ≃ Fin G.nE
  armEdge : ∀ v, G.Joins (edge (.inl v)) (site v) (G.terminal (root v))
  activeEdge : ∀ e, G.Joins (edge (.inr (.inl e))) (site (left e)) (site (right e))
  cycleEdge : ∀ i, G.Joins (edge (.inr (.inr i))) (site (.inr i)) (site (.inr (next i)))
  activeDegree : ∀ v, (∑ e, ((if left e = v then 1 else 0) + (if right e = v then 1 else 0))) =
    (match v with | .inl _ => 3 | .inr _ => 1 : ℕ)
  same : ∀ e, terminalBlue (root (left e)) = terminalBlue (root (right e))
  different : ∀ e, root (left e) ≠ root (right e)
  alternate : ∀ i, terminalBlue (root (.inr (next i))) = !terminalBlue (root (.inr i))
  second : ∀ i, root (.inr i) ≠ root (.inr (next (next i)))

namespace Layout
variable [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] (L : Layout G A B E)

def start : PhysicalIndex A B E → Fin G.nV
  | .inl v => L.site v
  | .inr (.inl e) => L.site (L.left e)
  | .inr (.inr i) => L.site (.inr i)

def finish : PhysicalIndex A B E → Fin G.nV
  | .inl v => G.terminal (L.root v)
  | .inr (.inl e) => L.site (L.right e)
  | .inr (.inr i) => L.site (.inr (L.next i))

theorem joins (i : PhysicalIndex A B E) : G.Joins (L.edge i) (L.start i) (L.finish i) := by
  rcases i with v | e | i
  · exact L.armEdge v
  · exact L.activeEdge e
  · exact L.cycleEdge i

def units (b : Bool) : PhysicalIndex A B E → ℕ
  | .inl v => if terminalBlue (L.root v) = b then 2 else 0
  | .inr (.inl e) => if terminalBlue (L.root (L.left e)) = b then 2 else 0
  | .inr (.inr _) => 1

def budget (b : Bool) (e : Fin G.nE) : ℕ := L.units b (L.edge.symm e)

theorem shared (e : Fin G.nE) : L.budget false e + L.budget true e = 2 := by
  rcases L.edge.surjective e with ⟨i,rfl⟩
  rcases i with v | a | i
  · cases h : terminalBlue (L.root v) <;> simp [budget,units,h]
  · cases h : terminalBlue (L.root (L.left a)) <;> simp [budget,units,h]
  · simp [budget,units]

theorem degree_eq (d : Fin G.nE → ℕ) (w : Fin G.nV) :
    degree G d w = ∑ i, ((if L.start i = w then d (L.edge i) else 0) +
                         (if L.finish i = w then d (L.edge i) else 0)) := by
  unfold degree
  rw [← Equiv.sum_comp L.edge]
  apply Finset.sum_congr rfl
  intro i _
  rcases L.joins i with j | j <;> simp [j,Nat.add_comm]

theorem capacity_eq (d : Fin G.nE → ℕ) (X : Finset (Fin G.nV)) :
    IsolatingCuts.capacity G d X = ∑ i, if (L.start i ∈ X ↔ L.finish i ∈ X) then 0 else d (L.edge i) := by
  unfold IsolatingCuts.capacity
  rw [← Equiv.sum_comp L.edge]
  apply Finset.sum_congr rfl
  intro i _
  rcases L.joins i with j | j <;> simp [j,iff_comm]

theorem terminal_count (t : Terminal n m) :
    2 * degree G (fun _ => 1) (G.terminal t) = ∑ v, if L.root v = t then 2 else 0 := by
  rw [L.degree_eq]
  have apart (v) : L.site v ≠ G.terminal t := L.ordinary v t
  simp [Fintype.sum_sum_type,start,finish,apart,G.terminal_injective.eq_iff,Finset.mul_sum,
    Nat.mul_add,mul_ite]
  rw [Finset.card_filter,Fintype.sum_sum_type]
  simp only [Nat.mul_add,Finset.mul_sum,mul_ite,Nat.mul_one,Nat.mul_zero]

/-! Evenness is preserved at every vertex. Arm and active rows are
already even. Both ends of the cyclic rows enumerate the same vertices. -/
theorem euler (b : Bool) : InnerEuler G (L.budget b) := by
  intro w _
  let unit (v : Fin G.nV) (ok : Bool) := if v = w ∧ ok then 1 else 0
  have row (v : Fin G.nV) (i : Terminal n m) :
      (if v = w then (if terminalBlue i = b then 2 else 0) else 0) =
        2 * unit v (decide (terminalBlue i = b)) := by
    by_cases h : v = w <;> by_cases c : terminalBlue i = b <;> simp [unit,h,c]
  let cyc (i : B) : ℕ := if L.site (.inr i) = w then 1 else 0
  have rot : (∑ i : B, cyc (L.next i)) = ∑ i,cyc i := Equiv.sum_comp L.next cyc
  rw [L.degree_eq]
  simp only [Fintype.sum_sum_type,start,finish,budget,Equiv.symm_apply_apply,units,row]
  change Even (_ + _ + (_ + ∑ i : B, (cyc i + cyc (L.next i)))) 
  have cycSum : (∑ i : B, (cyc i + cyc (L.next i))) = 2 * ∑ i,cyc i := by
    rw [Finset.sum_add_distrib,rot,two_mul]
  rw [cycSum]
  simp only [← Nat.mul_add,← Finset.mul_sum]
  exact even_two_mul _

end Layout
end Multiflow.DoubleClique.CanonicalCuts
