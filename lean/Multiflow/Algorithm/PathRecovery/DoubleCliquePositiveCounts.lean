import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Suppress zero-multiplicity records before writing physical paths. -/
namespace Multiflow.DoubleClique.RawPaths

open GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

def positiveCounts (ps : Counts G) : Counts G := ps.filter fun z => 0 < z.2

theorem positiveCounts_load (ps : Counts G) (e : Fin G.nE) :
    loadUnits (positiveCounts ps) e = loadUnits ps e := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    by_cases h : a.2 = 0
    · simp [positiveCounts,loadUnits,h] at ih ⊢
      exact ih
    · have p := Nat.pos_of_ne_zero h
      simp [positiveCounts,loadUnits,p,ih] at ih ⊢
      exact ih

theorem positiveCounts_reward (ps : Counts G) :
    rewardUnits (positiveCounts ps) = rewardUnits ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    by_cases h : a.2 = 0
    · simp [positiveCounts,rewardUnits,h] at ih ⊢
      exact ih
    · have p := Nat.pos_of_ne_zero h
      simp [positiveCounts,rewardUnits,p] at ih ⊢
      exact ih

theorem positiveCounts_optimal {c : Fin G.nE → ℕ} {k : ℕ} {ps : Counts G}
    (opt : Optimal G c (interpret k ps)) : Optimal G c (interpret k (positiveCounts ps)) := by
  refine ⟨⟨nonneg_interpret _ _,fun e => ?_⟩, fun H hH => ?_⟩
  · simpa only [load_interpret,positiveCounts_load] using opt.1.2 e
  · simpa only [value_interpret,positiveCounts_reward] using opt.2 H hH

theorem parse_positiveCounts (ps : Counts G) :
    parse G ((positiveCounts ps).map render) = some (positiveCounts ps) :=
  parse_of_render _ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

end Multiflow.DoubleClique.RawPaths
