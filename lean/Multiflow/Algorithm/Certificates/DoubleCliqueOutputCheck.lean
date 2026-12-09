import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Algorithm.Certificates.DoubleCliqueLengthCheck

/-! Soundness of checking the physical path counts and dual edge lengths
returned by the free weighted double-clique constructor. The reported
objective is recoverable from the paths. -/
namespace Multiflow.DoubleClique.OutputCheck

open GeneratorAssembly
variable {n m : ℕ}

def numerator (G : Network n m) (c lengths : Fin G.nE → ℕ) : ℕ :=
  ∑ e, lengths e * c e

def check (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ)
    (rows : List RawPaths.Record) (den : ℕ) (lengths : Fin G.nE → ℕ) : Bool :=
  match RawPaths.parse G rows with
  | none => false
  | some ps =>
    RawPaths.checkCapacity c k ps && decide (0 < den) &&
      decide (RawPaths.rewardUnits ps * den = numerator G c lengths * k) &&
      checkLengths G den lengths

/-- Recover the feasible paths and the particular admissible dual that attained
their value. The capacity-cone constructor uses these same lengths. -/
theorem check_primal_dual (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ)
    (rows : List RawPaths.Record) (den : ℕ) (lengths : Fin G.nE → ℕ)
    (ok : check G c k rows den lengths = true) :
    ∃ ps : Counts G, RawPaths.parse G rows = some ps ∧ 0 < k ∧
      Feasible G c (interpret k ps) ∧ Admissible G (fun e => (lengths e : ℝ) / den) ∧
      value (interpret k ps) = dualCost G c (fun e => (lengths e : ℝ) / den) := by
  cases parsed : RawPaths.parse G rows with
  | none => simp [check, parsed] at ok
  | some ps =>
    simp only [check, parsed, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨cap, hd⟩, eq⟩, dual⟩ := ok
    obtain ⟨feas, _⟩ := RawPaths.checkCapacity_sound c k ps cap
    have hk : 0 < k := by
      exact (of_decide_eq_true cap).1
    refine ⟨ps, rfl, hk, feas, checkLengths_sound G den hd lengths dual, ?_⟩
    rw [RawPaths.value_interpret]
    have cost : dualCost G c (fun e => (lengths e : ℝ) / den) =
        (numerator G c lengths : ℝ) / den := by
      unfold numerator dualCost
      push_cast
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [cost, div_eq_div_iff (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)
      (by exact_mod_cast hd.ne' : (den:ℝ) ≠ 0)]
    exact_mod_cast eq

/-- Acceptance certifies a feasible grid optimum against every real stock,
for any terminal part sizes. The equality with the parsed rows keeps this
conclusion tied to the case-specific output of the constructor. -/
theorem check_sound (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ)
    (rows : List RawPaths.Record) (den : ℕ) (lengths : Fin G.nE → ℕ)
    (ok : check G c k rows den lengths = true) :
    ∃ ps : Counts G, RawPaths.parse G rows = some ps ∧
      Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps) := by
  obtain ⟨ps, parsed, hk, feas, adm, eq⟩ := check_primal_dual G c k rows den lengths ok
  exact ⟨ps, parsed, optimal_of_dual adm feas eq, grid_interpret k hk _⟩

end Multiflow.DoubleClique.OutputCheck
