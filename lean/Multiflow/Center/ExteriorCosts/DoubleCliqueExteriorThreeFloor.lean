import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeRows
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPair
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeLaw

/-! A three-row certificate rules out exterior value minus four at an
actual one-arm site of a large-side minimum counterexample. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm JointCheck
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Each of the three minimizing split rows has exterior value minus
three or minus two. A noncanonical row has exactly one unit of chord
length, shared between the two virtual edges of its split. -/
theorem SingleArm.sharp_price_cases (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m}
    (T : Table s W S.price) (i : Fin 3) :
    (S.price (W i) = -2 ∧ ∃ x, W i = barrier s x i) ∨
    (S.price (W i) = -3 ∧ chords (pairing i) (fill s (W i)) = 1) := by
  have law := PriceThree.exterior_three_owner B dual
  have floor := S.seed_floor_four dual law T i
  have noFour : S.price (W i) ≠ -4 := by
    intro first
    obtain ⟨b,c,cross,same,firstRow,next⟩ := S.minus_four_companions dual law T i first
    have ij : i≠i+1 := by fin_cases i <;> decide
    have ik : i≠i+2 := by fin_cases i <;> decide
    have jk : i+1≠i+2 := by fin_cases i <;> decide
    let Y := entries i (W (i+1))
    let Z := entries i (W (i+2))
    have y := next (i+1) (i+2) ij ik jk
    have z := next (i+2) (i+1) ik ij jk.symm
    have side : SideRows s b c Y Z := by
      constructor
      · rcases y with ⟨a,d,off,_,near⟩|eq
        · exact Or.inr ⟨_,off,near,Prod.ext a (Prod.ext rfl d)⟩
        · exact Or.inl eq
      · rcases z with ⟨a,d,off,_,near⟩|eq
        · exact Or.inr ⟨_,off,near,Prod.ext a (Prod.ext d rfl)⟩
        · exact Or.inl (congrArg (fun p : Triple n m => (p.1,p.2.2,p.2.1)) eq)
    have actual := valid_of_table T i (natural b) (natural c)
    rw [firstRow] at actual
    exact incompatible_side_rows hn hm s b c cross same Y Z side actual
  have seed := T.seed i
  by_cases canonical : S.price (W i) = -2
  · exact Or.inl ⟨canonical,(T.seed_normal_iff i).mp canonical⟩
  · right
    constructor <;> omega

/-- The improved split lower bound applies to every exterior row. Equality
in the old bound would make this row a sharp witness on the given port,
while leaving the minimizing rows for the other two ports available. -/
theorem SingleArm.strict_split_lower (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (U : Row n m) (i : Fin 3)
    (long : 2 ≤ chords (pairing i) (fill s U)) :
    roundUp (rowParity U) (-1 - (chords (pairing i) (fill s U) : ℤ)) ≤ S.price U := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  have split := T.split U i
  unfold roundUp at split
  apply S.lower_grid
  by_contra! small
  have tight : S.price U = -2 - (chords (pairing i) (fill s U) : ℤ) := by omega
  let V (j : Fin 3) := if j=i then U else W j
  have TV : Table s V S.price := by
    refine ⟨T.center,T.parity,T.star,T.split,?_,T.uncross⟩
    intro j
    by_cases h : j=i
    · subst j
      simpa [V] using tight
    · simpa [V,h] using T.seed j
  have h := S.sharp_price_cases hn hm dual TV i
  simp only [V,if_pos rfl] at h
  rcases h with ⟨h,_⟩|⟨_,h⟩ <;> omega

end Multiflow.DoubleClique.Island.ExteriorPrice
