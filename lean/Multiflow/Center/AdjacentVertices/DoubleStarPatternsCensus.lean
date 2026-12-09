import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCheck
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! The six counts of adjacent-star patterns in the proof of Lemma C.6. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem bounds_checked : representatives.all
    (fun k => k.all fun i => decide (0<i.natAbs ∧ i.natAbs≤5))=true := by decide +kernel

theorem name_bounds {k : List Int} (hk : k∈representatives) :
    ∀ i∈k, 0<i.natAbs ∧ i.natAbs≤5 := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounds_checked _ hk) i hi)

theorem representatives_length : representatives.length=366 := by decide +kernel

private theorem increasing : representatives.Chain' (·<·) := by decide +kernel

theorem representatives_nodup : representatives.Nodup :=
  (List.chain'_iff_pairwise.mp increasing).nodup

/-- Group representatives by the number of same-color nominations at the
left star and the number of terminal arms at the right star. A right
one-arm word has four entries, and a right two-arm word has three. -/
def cellSize (active arms : Nat) : Nat :=
  (representatives.filter fun k => (k.drop 1 |>.take 3 |>.filter positive).length == active &&
    k.length + arms == 9).length

theorem census : cellSize 3 1=53 ∧ cellSize 2 1=124 ∧ cellSize 1 1=156 ∧
    cellSize 3 2=9 ∧ cellSize 2 2=11 ∧ cellSize 1 2=13 := by decide +kernel

def canonical {α : Type} [DecidableEq α] (c : α→Bool) (l h : List α) : List Int :=
  min (min (name c (orient false l ++ orient false h)) (name c (orient false l ++ orient true h)))
      (min (name c (orient true l ++ orient false h)) (name c (orient true l ++ orient true h)))

private theorem canonical_checked : representatives.all (fun k =>
    let l:=k.take 4
    let h:=k.drop 4
    leftOK l && farOK h && (canonical positive l h == k))=true := by decide +kernel

theorem representative_spec {k : List Int} (hk : k∈representatives) :
    leftOK (k.take 4)=true ∧ farOK (k.drop 4)=true ∧ canonical positive (k.take 4) (k.drop 4)=k := by
  have H := List.all_eq_true.mp canonical_checked k hk
  simpa [Bool.and_eq_true,and_assoc] using H

end Multiflow.DoubleClique.DoubleStarPatterns
