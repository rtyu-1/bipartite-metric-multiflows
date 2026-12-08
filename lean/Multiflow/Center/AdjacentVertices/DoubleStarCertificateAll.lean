import Multiflow.Center.AdjacentVertices.DoubleStarCertificateData
import Multiflow.Center.AdjacentVertices.DoubleStarPatternsData
import Multiflow.Center.AdjacentVertices.DoubleStarNamedLaws

namespace Multiflow.DoubleClique.DoubleStar
open Cases

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def checkedCases := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++
  batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++
  batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18

/-- The published traces use 485 steps in total and at most four per case. -/
theorem certificate_size :
    (checkedCases.map (fun e => e.2.length)).sum = 485 ∧
    (checkedCases.all (fun e => decide (e.2.length ≤ 4))) = true := by
  constructor <;> rfl

private theorem keys : checkedCases.map Prod.fst = DoubleStarPatterns.representatives := by rfl

private theorem verified : checkedCases.all (fun e => Certificate.check (testRules e.1) e.2) = true := by
  simp [checkedCases,List.all_append,
    batch0_checked,batch1_checked,batch2_checked,batch3_checked,batch4_checked,batch5_checked,
    batch6_checked,batch7_checked,batch8_checked,batch9_checked,batch10_checked,batch11_checked,
    batch12_checked,batch13_checked,batch14_checked,batch15_checked,batch16_checked,batch17_checked,batch18_checked]

/-- Each of the 366 ordered representatives contradicts the local
extension, witness, parity and uncrossing inequalities. -/
theorem certified_exclusion (p : List ℤ) (hp : p ∈ DoubleStarPatterns.representatives) :
    ¬∃ H, Compatible p H := by
  rw [← keys] at hp
  obtain ⟨⟨k,trace⟩,mem,rfl⟩ := List.mem_map.mp hp
  exact exclude_of_check k trace ((List.all_eq_true.mp verified) _ mem)

/-- The signed witness, parity and gluing inequalities in the proof of Lemma C.6 are
inconsistent on every representative. Free test labels use only its names. -/
theorem exclude_named (p : List ℤ) (hp : p ∈ DoubleStarPatterns.representatives)
    (H : Row → ℤ) (laws : NamedLaws p H) : False := by
  apply certified_exclusion p hp
  refine ⟨H,⟨?_,?_,?_,?_,?_⟩⟩
  · intro z hz
    exact ⟨validSeed p z hz,laws.witnesses z hz⟩
  · intro x vx t ok
    change (named p t.first && named p t.second) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact (roundThird_le_iff _ _ _ (laws.parity x vx)).2 (laws.glue x vx _ _ _ ok.1 ok.2)
  · intro x vx
    have := laws.parity x vx
    change (H x - rowParity x) % 2 = 0
    omega
  · intro x y hx hy
    exact ⟨validMeet p x y hx hy,validJoin p x y hx hy,validJoin p y x hy hx⟩
  · exact laws.uncross

end Multiflow.DoubleClique.DoubleStar
