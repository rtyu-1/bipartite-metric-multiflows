import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialDependence

/-! A single scan of the positive coordinates of a null direction gives
the minimum ratio used to remove a column from the current support. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical.SupportReduction
open AlgorithmArithmeticCG (BoundedWork)
variable {n : Nat}

private inductive Minimum (x w : Vec n) (rows : List (Fin n)) where
  | empty (no : ∀ i ∈ rows, ¬ 0 < w i)
  | found (value : ℚ) (source : ∃ i ∈ rows, 0 < w i ∧ x i / w i = value)
      (least : ∀ i ∈ rows, 0 < w i → value ≤ x i / w i)

private def minimumWork (x w : Vec n) :
    (rows : List (Fin n)) → BoundedWork (Minimum x w rows) (3 * rows.length)
  | [] => ⟨.empty (by simp), 0, Nat.zero_le _⟩
  | i :: rows => by
    let tail := minimumWork x w rows
    have budget (k : Nat) (hk : k ≤ 3) : tail.ops + k ≤ 3*(i::rows).length := by
      simp only [List.length_cons]
      have := tail.ops_le
      omega
    if hi : 0 < w i then
      let q := x i / w i
      have atHead : ∃ j ∈ i::rows, 0 < w j ∧ x j / w j = q := ⟨i,by simp,hi,rfl⟩
      match tail.value with
      | .empty no =>
        refine ⟨.found q atHead ?_, tail.ops+2, budget 2 (by decide)⟩
        intro j mem hj
        rcases List.mem_cons.mp mem with rfl | mem
        · exact le_rfl
        · exact (no j mem hj).elim
      | .found best fromTail least =>
        refine ⟨.found (min q best) ?_ ?_, tail.ops+3, budget 3 (by decide)⟩
        · by_cases choose : q ≤ best
          · simpa only [min_eq_left choose] using atHead
          · rw [min_eq_right (le_of_not_ge choose)]
            obtain ⟨j,hj,hp,eq⟩ := fromTail
            exact ⟨j,List.mem_cons_of_mem i hj,hp,eq⟩
        · intro j mem hj
          rcases List.mem_cons.mp mem with rfl | mem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (least _ mem hj)
    else
      refine ⟨?_,tail.ops+1,budget 1 (by decide)⟩
      match tail.value with
      | .empty no =>
        refine .empty (fun j mem => ?_)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hi
        · exact no j mem
      | .found best fromTail least =>
        refine .found best ?_ (fun j mem hj => ?_)
        · obtain ⟨j,mem,hj,eq⟩ := fromTail
          exact ⟨j,List.mem_cons_of_mem i mem,hj,eq⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact (hi hj).elim
          · exact least _ mem hj

structure RatioWork (x w : Vec n) where
  value : ℚ
  attained : ∃ i, 0 < w i ∧ x i / w i = value
  le : ∀ i, 0 < w i → value ≤ x i / w i
  ops : Nat
  ops_le : ops ≤ 3*n

/-- Each coordinate costs one sign comparison. A positive coordinate adds
one division, and each positive coordinate after the first adds a comparison. -/
def ratioWork (x w : Vec n) (pos : ∃ i, 0 < w i) : RatioWork x w := by
  let run := minimumWork x w (List.finRange n)
  match run.value with
  | .empty no =>
    exfalso
    obtain ⟨i,h⟩ := pos
    exact no i (List.mem_finRange i) h
  | .found q source least =>
    exact ⟨q,by simpa using source, fun i => least i (List.mem_finRange i),
      run.ops, by simpa only [List.length_finRange] using run.ops_le⟩

end Multiflow.AlgorithmArithmetic.InitialBox.Physical.SupportReduction
