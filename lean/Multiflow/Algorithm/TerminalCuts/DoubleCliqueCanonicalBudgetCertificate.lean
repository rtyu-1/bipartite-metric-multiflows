import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalColorTable
import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalSpectrum

/-! The two budget arrays reconstructed from the graph have the Euler and
isolating-cut properties required to solve their integer color problems. -/
namespace Karzanov.DoubleClique.CanonicalCuts.ColorTable
open Island
variable {n m : ℕ} {G : Network n m}

theorem euler_of_layout (layout : HasCanonicalLayout G) (b : Bool) : InnerEuler G (budgets G b) := by
  obtain ⟨_,_,_,⟨L⟩⟩ := layout
  rw [exact_budget L]
  exact L.euler b

theorem isolating_of_layout (layout : HasCanonicalLayout G) (c : Fin G.nE → ℕ) (unit : ∀ e,c e=1)
    (t : Terminal n m) (X : Finset (Fin G.nV)) (isol : ∀ s, G.terminal s∈X ↔ s=t) :
    2*degree G c (G.terminal t) ≤ IsolatingCuts.capacity G (budgets G (terminalBlue t)) X := by
  obtain ⟨_,_,_,⟨L⟩⟩ := layout
  rw [funext unit,exact_budget L]
  exact L.isolating t X isol

/-- Degree parity is tested from the two actual tables before entering
the integer solvers. -/
def evenTest (G : Network n m) (d : Bool → Fin G.nE → ℕ) : Bool :=
  (List.finRange G.nV).all fun v =>
    !(decide (∀ t,v≠G.terminal t)) ||
      (decide (Even (degree G (d false) v)) && decide (Even (degree G (d true) v)))

theorem evenTest_iff (d : Bool → Fin G.nE → ℕ) : evenTest G d=true ↔ ∀ b,InnerEuler G (d b) := by
  simp only [evenTest,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,Bool.and_eq_true,decide_eq_true_eq,InnerEuler]
  constructor
  · intro ok b v o
    rcases ok v with no|both
    · contradiction
    · cases b <;> simp_all
  · intro ok v
    by_cases h : ∀ t,v≠G.terminal t
    · exact Or.inr ⟨ok false v h,ok true v h⟩
    · exact Or.inl h

theorem evenTest_layout (layout : HasCanonicalLayout G) : evenTest G (budgets G)=true :=
  (evenTest_iff _).mpr (euler_of_layout layout)

end Karzanov.DoubleClique.CanonicalCuts.ColorTable
