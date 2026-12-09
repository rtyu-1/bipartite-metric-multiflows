import Multiflow.Algorithm.Certificates.DoubleCliqueOutputCheck
import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Interface between an exact rational LP backend and the value queries in
the recursive constructor. The LP certificate may have any positive primal
denominator; checking its objective makes no use of a target-grid theorem. -/
namespace Multiflow.DoubleClique.Island.EdgePriceQuery

open GeneratorAssembly OutputCheck

variable {n m : ℕ}

structure Answer (G : Network n m) where
  doubled : ℕ
  pathDen : ℕ
  paths : List RawPaths.Record
  dualDen : ℕ
  lengths : Fin G.nE → ℕ

/-- Test the claimed doubled optimum by integer arithmetic against its dual
cost; use the physical paths to certify attainment of the same cost. -/
def Answer.check {G : Network n m} (a : Answer G) (c : Fin G.nE → ℕ) : Bool :=
  OutputCheck.check G c a.pathDen a.paths a.dualDen a.lengths &&
    decide (a.doubled * a.dualDen = 2 * numerator G c a.lengths)

theorem Answer.value_eq {G : Network n m} (a : Answer G) (c : Fin G.nE → ℕ)
    (ok : a.check c = true) (F : Stock G) (opt : Optimal G c F) :
    (a.doubled : ℝ) = 2 * value F := by
  obtain ⟨valid, observed⟩ := Bool.and_eq_true_iff.mp ok
  have num := of_decide_eq_true observed
  obtain ⟨ps,h,found,_⟩ := check_sound G c a.pathDen a.paths a.dualDen a.lengths valid
  have hval := (opt.2 _ found.1).antisymm (found.2 _ opt.1)
  simp only [OutputCheck.check, h, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨cap,hd⟩,eq⟩,_⟩ := valid
  have hk : 0 < a.pathDen := (of_decide_eq_true cap).1
  rw [← hval, RawPaths.value_interpret, ← mul_div_assoc, eq_div_iff (by exact_mod_cast hk.ne')]
  have eq' : (RawPaths.rewardUnits ps : ℝ) * a.dualDen =
      (numerator G c a.lengths : ℝ) * a.pathDen := by exact_mod_cast eq
  have num' : (a.doubled : ℝ) * a.dualDen = 2 * (numerator G c a.lengths : ℝ) := by
    exact_mod_cast num
  apply mul_right_cancel₀ (by exact_mod_cast hd.ne' : (a.dualDen:ℝ) ≠ 0)
  calc
    _ = (a.doubled * (a.dualDen:ℝ)) * a.pathDen := by ring
    _ = 2 * ((numerator G c a.lengths : ℝ) * a.pathDen) := by rw [num']; ring
    _ = _ := by rw [← eq']; ring

/-- A backend returning passing primal/dual answers on the queried topology
instantiates the exact scalar interface assumed by the split and edge scans. -/
theorem exactValue_of_checked (G : Network n m) (hn : 0 < n) (hm : 0 < m)
    (answer : (Fin G.nE → ℕ) → Answer G) (ok : ∀ c, (answer c).check c = true) :
    ExactValue G (fun c => (answer c).doubled) :=
  exactValue_of_optimal _ (pinned_minmax G hn hm)
    (fun c F hF => (answer c).value_eq c (ok c) F hF)

end Multiflow.DoubleClique.Island.EdgePriceQuery
