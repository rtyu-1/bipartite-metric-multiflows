import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNaturalTail
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorSharedMidpoint
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorCanonicalNominations

/-! The three physical split minimizers at a single-arm site have zero
chord cost. They can be chosen simultaneously with a common exterior
function, and their nominated sites obey the pairwise metric tests. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Both nonselected ports have the nominated label, and the selected
port has the true terminal label. This holds for every sharp table. -/
theorem SingleArm.sharp_normal_form (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m}
    (T : Table s W S.price) (i : Fin 3) :
    S.price (W i) = -2 ∧ ∃ x, W i = barrier s x i := by
  rcases S.sharp_price_cases hn hm dual T i with good|⟨three,_⟩
  · exact good
  · obtain ⟨a,b,mid⟩ := S.minus_three_midpoint_tail hn hm dual T i three
    exact (S.minus_three_no_midpoint_tail hn hm dual T i three a b mid).elim

open private chord_parity from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorStrongSplit

/-- On an arbitrary row the normalized split cost is either attained by
a canonical witness, or at least two units above the sharp value. -/
theorem SingleArm.split_cost_gap (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (U : Row n m) (i : Fin 3) :
    (S.price U = -2 ∧ ∃ x, U = barrier s x i) ∨
    0 ≤ S.price U + (chords (pairing i) (fill s U) : ℤ) := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  have lower := T.split U i
  unfold roundUp at lower
  by_cases tight : S.price U = -2 - (chords (pairing i) (fill s U) : ℤ)
  · let V (j : Fin 3) := if j=i then U else W j
    have TV : Table s V S.price := by
      refine ⟨T.center,T.parity,T.star,T.split,?_,T.uncross⟩
      intro j
      by_cases h : j=i
      · subst j
        simpa [V] using tight
      · simpa [V,h] using T.seed j
    exact Or.inl (by simpa [V] using S.sharp_normal_form hn hm dual TV i)
  · have f := S.price_parity U
    have g := chord_parity s U i
    right
    omega

/-- The three rows are realized by minimizing potentials on the actual
split children. Each pair of nominations is tested against the same
physical exterior function. -/
theorem SingleArm.normal_split_minimizers (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (x : Fin 3 → Site n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      (∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (barrier s (x i) i) = profile D (CenterSplit.extension D (pairing i) (g i)) ∧
        S.price (barrier s (x i) i) = -2) ∧
      ∀ i j, i≠j → JointCheck.nominationConditions s (x i) (x j) := by
  obtain ⟨W,g,physical,T,_⟩ := S.finite_table dual
  choose x names using fun i => (S.sharp_normal_form hn hm dual T i).2
  refine ⟨x,g,?_,?_⟩
  · intro i
    rw [← names i]
    exact ⟨(physical i).1,(physical i).2,(S.sharp_normal_form hn hm dual T i).1⟩
  · intro i j ij
    exact S.canonical_nominations dual (PriceThree.exterior_three_owner B dual) T i j ij _ _
      (names i) (names j)

end Multiflow.DoubleClique.Island.ExteriorPrice
