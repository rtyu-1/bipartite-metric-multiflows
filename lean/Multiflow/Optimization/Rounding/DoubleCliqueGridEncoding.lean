import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue
import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts
import Mathlib.Algebra.Order.Floor.Ring

/-! Encode each weight of a particular grid stock. Reuse the existing
checked optimum's dual certificate when serializing these physical rows. -/
namespace Multiflow.DoubleClique.RawPaths

open GeneratorAssembly OutputCheck Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

noncomputable def stockCounts (k : ℕ) (F : Stock G) : Counts G :=
  F.map fun z => (z.1,⌊(k : ℝ) * z.2⌋₊)

theorem interpret_stockCounts {k : ℕ} (hk : 0 < k) (F : Stock G) (grid : OnGrid k F) :
    interpret k (stockCounts k F) = F := by
  induction F with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨a,ha⟩ := grid z List.mem_cons_self
    have tail := ih (fun r hr => grid r (List.mem_cons_of_mem _ hr))
    simp only [interpret,stockCounts,List.map_cons] at tail ⊢
    rw [tail,ha,Nat.floor_natCast]
    congr 2
    rw [div_eq_iff (by exact_mod_cast hk.ne')]
    simpa only [mul_comm] using ha.symm

/-- Given checked dual lengths, any particular optimal grid path list
passes the unchanged parser and integer checker, with its original order
and multiplicities after deletion of zero rows. -/
theorem check_counts {c : Fin G.nE → ℕ} {k : ℕ} (hk : 0 < k)
    (ps : Counts G) (opt : Optimal G c (interpret k ps))
    (answer : Answer G) (accepted : answer.check c = true) :
    check G c k ((positiveCounts ps).map render) answer.dualDen answer.lengths = true := by
  let qs := positiveCounts ps
  have qopt := positiveCounts_optimal opt
  have parse := parse_positiveCounts ps
  have original := accepted
  obtain ⟨accepted,eq⟩ := Bool.and_eq_true_iff.mp accepted
  have hi := of_decide_eq_true eq
  cases h : RawPaths.parse G answer.paths with
  | none => simp [check,h] at accepted
  | some old =>
    simp only [check,h,Bool.and_eq_true_iff,decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨_,hd⟩,_⟩,lengths⟩ := accepted
    rw [check,parse]
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
    have castk : 0 < (k : ℝ) := by exact_mod_cast hk
    refine ⟨⟨⟨?_,hd⟩,?_⟩,lengths⟩
    · apply decide_eq_true
      refine ⟨hk,fun e => ?_⟩
      have hcap := qopt.1.2 e
      rw [load_interpret,div_le_iff₀ castk,mul_comm] at hcap
      exact_mod_cast hcap
    · have val := answer.value_eq c original _ qopt
      rw [value_interpret,← mul_div_assoc,eq_div_iff castk.ne'] at val
      have a : answer.doubled * k = 2 * rewardUnits qs := by exact_mod_cast val
      change rewardUnits qs * answer.dualDen = numerator G c answer.lengths * k
      apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
      calc
        2 * (rewardUnits qs * answer.dualDen) = (answer.doubled * k) * answer.dualDen := by rw [← Nat.mul_assoc,a]
        _ = (answer.doubled * answer.dualDen) * k := by ac_rfl
        _ = 2 * (numerator G c answer.lengths * k) := by rw [hi,Nat.mul_assoc]

end Multiflow.DoubleClique.RawPaths
