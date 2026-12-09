import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Assign each oriented terminal pair a signed bit coordinate that realizes
its distance. This fixes the score for a whole class of routes. -/
namespace Multiflow.DoubleClique.LaneClass
open OptimizedPricing SparseNewton
variable {n m : ℕ}

def count (n m : ℕ) := k n m + k n m

def score (c : Fin (count n m)) (t : Terminal n m) : ℤ :=
  (finSumFinEquiv.symm c : Fin (k n m) ⊕ Fin (k n m)).elim
    (fun i => terminalValue (number.symm i) t) (fun i => -terminalValue (number.symm i) t)

theorem score_lipschitz (c : Fin (count n m)) (s t : Terminal n m) :
    score c t - score c s ≤ (dist s t : ℤ) := by
  have h (i : Fin (k n m)) := abs_le.mp (terminalValue_le (number.symm i) s t)
  generalize eq : (finSumFinEquiv.symm c : Fin (k n m) ⊕ Fin (k n m)) = side
  cases side with
  | inl i => simp [score,eq]; linarith only [(h i).1]
  | inr i => simp [score,eq]; linarith only [(h i).2]

private theorem exists_score (s t : Terminal n m) :
    ∃ c : Fin (count n m), score c t - score c s = dist s t := by
  obtain ⟨i,eq⟩ := terminalValue_attains s t
  rcases abs_choice (terminalValue i s - terminalValue i t) with a | a
  · refine ⟨finSumFinEquiv (Sum.inr (number i) : Fin (k n m) ⊕ Fin (k n m)),?_⟩
    simp only [score,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    linarith only [eq,a]
  · refine ⟨finSumFinEquiv (Sum.inl (number i) : Fin (k n m) ⊕ Fin (k n m)),?_⟩
    simp only [score,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    linarith only [eq,a]

private def find (s t : Terminal n m) :=
  (List.finRange (count n m)).find? fun c => decide (score c t - score c s = dist s t)

def choose (s t : Terminal n m) : Fin (count n m) :=
  (find s t).getD (finSumFinEquiv (Sum.inl (number (Sum.inl ())) : Fin (k n m) ⊕ Fin (k n m)))

theorem choose_score (s t : Terminal n m) : score (choose s t) t - score (choose s t) s = dist s t := by
  cases h : find s t with
  | none =>
    obtain ⟨c,hc⟩ := exists_score s t
    have no := List.find?_eq_none.mp h c (List.mem_finRange _)
    simp [hc] at no
  | some c =>
    have ok := List.find?_some (show (List.finRange (count n m)).find?
      (fun i => decide (score i t - score i s = dist s t)) = some c from h)
    simpa [choose,h] using of_decide_eq_true ok

end Multiflow.DoubleClique.LaneClass
