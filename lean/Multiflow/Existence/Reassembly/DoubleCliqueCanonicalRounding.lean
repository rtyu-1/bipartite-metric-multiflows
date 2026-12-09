import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalLayout

namespace Multiflow.DoubleClique.CanonicalCuts.Layout
open Island
open scoped Classical
variable {n m : ℕ} {G : Network n m} {A B E : Type*}
  [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
  (L : Layout G A B E)

/-- Every physical isolating shore meets the required doubled terminal
degree in its own color's canonical budget. -/
theorem isolating (t : Terminal n m) (X : Finset (Fin G.nV))
    (isol : ∀ s, G.terminal s ∈ X ↔ s = t) :
    2 * degree G (fun _ => 1) (G.terminal t) ≤ IsolatingCuts.capacity G (L.budget (terminalBlue t)) X := by
  let inside (v : A ⊕ B) := decide (L.site v ∈ X)
  let b := terminalBlue t
  have test := shore_capacity terminalBlue L.root L.left L.right L.next L.activeDegree
    L.same L.different L.alternate L.second t inside
  rw [L.terminal_count,L.capacity_eq]
  apply test.trans_eq
  let arm (v : A ⊕ B) : ℕ := if terminalBlue (L.root v) = b ∧ inside v ≠ decide (L.root v = t) then 2 else 0
  let act (e : E) : ℕ := if terminalBlue (L.root (L.left e)) = b ∧ inside (L.left e) ≠ inside (L.right e) then 2 else 0
  let cycle (i : B) : ℕ := if inside (.inr i) = inside (.inr (L.next i)) then 0 else 1
  let fee (i) := if (L.start i ∈ X ↔ L.finish i ∈ X) then 0 else L.budget b (L.edge i)
  have ac (v) : fee (.inl v) = arm v := by
    by_cases col : terminalBlue (L.root v) = b <;> by_cases s : L.site v ∈ X <;>
      by_cases r : L.root v = t <;> simp [fee,budget,units,start,finish,arm,inside,isol,col,s,r]
  have ec (e) : fee (.inr (.inl e)) = act e := by
    by_cases col : terminalBlue (L.root (L.left e)) = b <;>
      by_cases x : L.site (L.left e) ∈ X <;> by_cases y : L.site (L.right e) ∈ X <;>
        simp [fee,budget,units,start,finish,act,inside,col,x,y]
  have cc (i) : fee (.inr (.inr i)) = cycle i := by
    by_cases x : L.site (.inr i) ∈ X <;> by_cases y : L.site (.inr (L.next i)) ∈ X <;>
      simp [fee,budget,units,start,finish,cycle,inside,x,y]
  change ((∑ v, arm v) + ∑ e,act e) + ∑ i,cycle i = ∑ j : PhysicalIndex A B E,fee j
  conv_rhs => rw [Fintype.sum_sum_type]
  conv_rhs => rhs; rw [Fintype.sum_sum_type]
  simp only [ac,ec,cc,Nat.add_assoc]

include L in
/-- The physical AAA/ABB layout yields both inner Eulerian budgets
and every isolating-cut bound. Hence a unit-capacity graph of this form
admits a half-integral optimal multiflow. -/
theorem gridOpt (dual : PinnedDuality G) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    GridOpt G (fun _ => 1) 2 :=
  IsolatingCuts.half_of_isolating_cuts dual red blue _ L.budget
    (fun e => (L.shared e).le) L.euler L.isolating

end Multiflow.DoubleClique.CanonicalCuts.Layout
