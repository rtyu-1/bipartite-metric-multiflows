import Multiflow.Model.Duality.DoubleCliqueFreeDuality
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! Two nested cuts around each root of a fixed color bound every
pinned potential from below. Only the two endpoint root labels can pay
on each layer of a physical edge. -/
namespace Multiflow.DoubleClique.Island.IsolatingCuts
open scoped Classical
variable {n m : ℕ} {G : Network n m}

def capacity (G : Network n m) (d : Fin G.nE → ℕ) (X : Finset (Fin G.nV)) : ℕ :=
  ∑ e, if ((G.edge e).1 ∈ X ↔ (G.edge e).2 ∈ X) then 0 else d e

private def fringe (blue inner : Bool) : Site n m → Option (Terminal n m)
  | .center => none
  | .left a => if blue then none else some (.inl a)
  | .right b => if blue then some (.inr b) else none
  | .midpoint a b => if inner then none else if blue then some (.inr b) else some (.inl a)

private def difference {T : Type} [DecidableEq T] : Option T → Option T → ℕ
  | none, none => 0
  | some _, none | none, some _ => 1
  | some a, some b => if a = b then 0 else 2

private theorem difference_sum {T : Type} [Fintype T] [DecidableEq T] (a b : Option T) :
    (∑ t : T, if (a = some t ↔ b = some t) then 0 else 1) = difference a b := by
  cases a with
  | none =>
    cases b with
    | none => simp [difference]
    | some b => simp [difference]
  | some a =>
    cases b with
    | none => simp [difference]
    | some b =>
      by_cases eq : a = b
      · simp [eq,difference]
      · have add (t : T) : (if (some a = some t ↔ some b = some t) then 0 else 1 : ℕ) =
            (if a = t then 1 else 0) + (if b = t then 1 else 0) := by
          by_cases atA : a = t <;> by_cases atB : b = t <;> simp_all
        simp_rw [add]
        simp [Finset.sum_add_distrib,difference,eq]

private theorem distance_budget (blue : Bool) (p q : Site n m) :
    difference (fringe blue false p) (fringe blue false q) +
      difference (fringe blue true p) (fringe blue true q) ≤ siteDist p q := by
  cases blue <;> cases p <;> cases q <;>
    simp [fringe,difference,siteDist,leftPrice,rightPrice] <;>
    split_ifs <;> simp_all

private def shore (f : Pinned G) (blue inner : Bool) (t : Terminal n m) : Finset (Fin G.nV) :=
  Finset.univ.filter (fun v => fringe blue inner (f.val v) = some t)

private theorem isolates (f : Pinned G) (blue inner : Bool) (t : Terminal n m)
    (ht : terminalBlue t = blue) (s : Terminal n m) :
    G.terminal s ∈ shore f blue inner t ↔ s = t := by
  simp only [shore,Finset.mem_filter,Finset.mem_univ,true_and,f.property]
  cases blue <;> cases s <;> cases t <;> simp_all [terminalBlue,natural,fringe]

private theorem layer (f : Pinned G) (blue inner : Bool) (d : Fin G.nE → ℕ) :
    (∑ t, capacity G d (shore f blue inner t)) =
      ∑ e, difference (fringe blue inner (f.val (G.edge e).1))
        (fringe blue inner (f.val (G.edge e).2)) * d e := by
  unfold capacity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← difference_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [shore,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> simp

/-- Isolating-cut lower bounds imply the same lower bound on the value
of an actual feasible stock, using the finite potential duality of this
physical graph. No prespecified color stock or packing is required. -/
theorem stock_of_cuts (dual : PinnedDuality G) (b : Bool) (d : Fin G.nE → ℕ)
    (quota : Terminal n m → ℕ) (off : ∀ t, terminalBlue t ≠ b → quota t = 0)
    (cut : ∀ t, terminalBlue t = b → ∀ X : Finset (Fin G.nV),
      (∀ s, G.terminal s ∈ X ↔ s = t) → quota t ≤ capacity G d X) :
    ∃ F : Stock G, Feasible G d F ∧ (∑ t, (quota t : ℝ)) ≤ value F := by
  obtain ⟨F,f,nn,bud,val⟩ := dual (fun e => (d e : ℝ)) (fun e => Nat.cast_nonneg _)
  refine ⟨F,⟨nn,bud⟩,?_⟩
  have low inner : (∑ t,quota t) ≤ ∑ t, capacity G d (shore f b inner t) := by
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : terminalBlue t = b
    · exact cut t ht _ (isolates f b inner t ht)
    · simp [off t ht]
  have le := add_le_add (low false) (low true)
  rw [layer,layer] at le
  have count : 2 * (∑ t,quota t) ≤ ∑ e, siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) * d e := by
    rw [two_mul]
    apply le.trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (distance_budget b _ _)
  have doubled : 2 * value F = ((∑ e, siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) * d e : ℕ) : ℝ) := by
    rw [val,Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    unfold lengthOf
    ring
  have realCount : (2:ℝ) * (∑ t,(quota t : ℝ)) ≤ 2 * value F := by
    rw [doubled]
    exact_mod_cast count
  linarith

end Multiflow.DoubleClique.Island.IsolatingCuts
