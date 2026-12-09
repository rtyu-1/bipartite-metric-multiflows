import Multiflow.Center.AdjacentVertices.DoubleStarBounds

/-! Separate the tripled local bill into its physical cases. Only a one-arm
end may be split; unlisted operation codes use the unmodified layout. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island
variable {n m : ℕ}

/-- For a four-leaf exterior, the gluing inequality comprises one uncut
extension family and the three possible pairings at each of the two ends. -/
theorem one_glue (H : List (Site n m) → ℤ)
    (s x y z t i j k : Site n m)
    (keep : ∀ A B C D g u v,
      -(keepBill s [t] A B [C,D] g u v : ℤ) ≤ 3*H [A,B,C,D])
    (leftSplit : ∀ A B C D u (g : Fin 3),
      -(splitBill s A B [t,C,D] g.val u : ℤ) ≤ 3*H [A,B,C,D])
    (rightSplit : ∀ A B C D u (g : Fin 3),
      -(splitBill t C D [s,A,B] g.val u : ℤ) ≤ 3*H [A,B,C,D]) :
    ∀ row, row.length = 4 → ∀ g u v,
      -(extension [s,x,y,z,t,i,j,k] row g u v : ℤ) ≤ 3*H row := by
  intro row hr g u v
  obtain ⟨A,B,C,D,rfl⟩ : ∃ A B C D, row=[A,B,C,D] := by
    let [A,B,C,D] := row
    exact ⟨A,B,C,D,rfl⟩
  change -((scaledLocal s [t] A B [C,D] g u v : ℕ) : ℤ) ≤ _
  unfold scaledLocal
  split
  · rename_i cut
    exact leftSplit A B C D u ⟨g-7,by omega⟩
  split
  · rename_i cut
    exact rightSplit A B C D u ⟨g-10,by omega⟩
  · exact keep A B C D g u v

/-- At a two-arm right end there is only one exterior port and only the
single-arm left end supplies split lower tests. -/
theorem two_glue (H : List (Site n m) → ℤ)
    (s x y z t k a : Site n m)
    (keep : ∀ A B C g u v,
      -(keepBill s [t,k] A B [C] g u v : ℤ) ≤ 3*H [A,B,C])
    (leftSplit : ∀ A B C u (g : Fin 3),
      -(splitBill s A B [t,k,C] g.val u : ℤ) ≤ 3*H [A,B,C]) :
    ∀ row, row.length = 3 → ∀ g u v,
      -(extension [s,x,y,z,t,k,a] row g u v : ℤ) ≤ 3*H row := by
  intro row hr g u v
  obtain ⟨A,B,C,rfl⟩ := List.length_eq_three.mp hr
  change -((scaledLocal s [t,k] A B [C] g u v : ℕ) : ℤ) ≤ _
  unfold scaledLocal
  split
  · rename_i cut
    exact leftSplit A B C u ⟨g-7,by omega⟩
  · rw [if_neg (by simp)]
    exact keep A B C g u v

end Multiflow.DoubleClique.DoubleStar
