import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoadRows

/-! Count local fragment visits in both orientations of every open chain.
The bound concerns visits during traversal. Port lookup, input validation
and loop erasure have their own costs. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

variable {n m a : ℕ} {G : Network n m}

private def visited (D : Diagram G a) (p : End a) : Finset (Fin a) :=
  if free : D.seam p = none then (trace D p free).2.val.atoms.toFinset else ∅

private theorem visit_mem (D : Diagram G a) {p : End a} {i : Fin a}
    (h : i ∈ visited D p) : ∃ free : D.seam p = none, i ∈ (trace D p free).2.val.atoms := by
  unfold visited at h
  split at h
  · exact ⟨‹_›,List.mem_toFinset.mp h⟩
  · simp at h

/-- An atom in an open component is reached only from its two free ends. -/
private theorem starts_per_atom (D : Diagram G a) (S : Finset (End a)) (i : Fin a) :
    (S.filter (fun p => i ∈ visited D p)).card ≤ 2 := by
  classical
  let F := S.filter (fun p => i ∈ visited D p)
  by_cases h : F.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨fp,ip⟩ := visit_mem D (Finset.mem_filter.mp hp).2
    let z := trace D p fp
    have subset : F ⊆ {p,z.1} := by
      intro q hq
      obtain ⟨fq,iq⟩ := visit_mem D (Finset.mem_filter.mp hq).2
      rcases z.2.val.ends_of_shared (trace D q fq).2.val fp fq ip iq with same | swapped
      · exact Finset.mem_insert.mpr (.inl same.1.symm)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr swapped.2.symm))
    exact (Finset.card_le_card subset).trans Finset.card_le_two
  · change F.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem traversal_visits_le (D : Diagram G a) (S : Finset (End a)) :
    ∑ p ∈ S, (visited D p).card ≤ 2*a := by
  classical
  calc
    _ = ∑ p ∈ S, ∑ i : Fin a, if i ∈ visited D p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp
    _ = ∑ i : Fin a, ∑ p ∈ S, if i ∈ visited D p then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i : Fin a, 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa using starts_per_atom D S i
    _ = 2*a := by simp [Nat.mul_comm]

open private ends_distinct from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkLoadRows

namespace Input
variable (A : Input G a)

/-- The same journey supplies the emitted row and its number of fragment visits.
Both directions are charged even though only one direction can emit. -/
private def measuredEnd (ok : A.valid = true) (p : End a) : Option RawPaths.Record × ℕ :=
  if free : A.mate p = none then
    let j := A.journey ok p free
    let row := if number p < number j.finish then
      (j.emit A).map fun r => RawPaths.render (r,1)
    else none
    (row,j.path.atoms.length)
  else (none,0)

private theorem measuredEnd_row (ok : A.valid = true) (p : End a) :
    (A.measuredEnd ok p).1 = A.select ok p := by
  unfold measuredEnd select
  split <;> rfl

private theorem measuredEnd_visits (ok : A.valid = true) (p : End a) :
    (A.measuredEnd ok p).2 = (visited (A.diagram ok) p).card := by
  by_cases free : A.mate p = none
  · have seam : (A.diagram ok).seam p = none := free
    simp only [measuredEnd,dif_pos free,visited,dif_pos seam]
    exact (List.toFinset_card_of_nodup (A.journey ok p free).distinct).symm
  · have seam : (A.diagram ok).seam p ≠ none := free
    simp [measuredEnd,free,visited,seam]

/-- Count fragment visits of the submitted open chains while producing the
same row list as the original reader. Rejected inputs start no traversals. -/
def runAllCounted : Option (List RawPaths.Record) × ℕ :=
  if ok : A.valid = true then
    let measured := (ends a).map (A.measuredEnd ok)
    (some (measured.filterMap Prod.fst), (measured.map Prod.snd).sum)
  else (none,0)

theorem runAllCounted_rows : A.runAllCounted.1 = A.runAll := by
  unfold runAllCounted runAll
  split <;> try rfl
  simp [ends,List.filterMap_map,Function.comp_def,measuredEnd_row]

/-- With `a` submitted rows, traversal visits at most `2*a` rows in total,
including the larger endpoint of each open chain. -/
theorem runAllCounted_visits : A.runAllCounted.2 ≤ 2*a := by
  unfold runAllCounted
  split
  next ok =>
    simp only [List.map_map,Function.comp_def,measuredEnd_visits]
    rw [← List.sum_toFinset _ (ends_distinct a)]
    exact traversal_visits_le _ _
  next => exact Nat.zero_le _

end Input
end Multiflow.DoubleClique.Island.Frozen.WalkTrace
