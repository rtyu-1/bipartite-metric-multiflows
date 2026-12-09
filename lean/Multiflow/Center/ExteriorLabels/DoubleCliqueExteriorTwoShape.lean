import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoTails

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
open private three_at_two from Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorThreeOwner
open private chord_cyclic star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- At price minus four the nonspecified ends coincide, and the specified
end is the center or an opposite-color natural root. -/
theorem SingleArm.minus_four_shape (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3) (price : S.price (W i) = -4) :
    W i (i+1) = W i (i+2) ∧
    (W i i = .center ∨ ∃ t : Terminal n m, dist s t = 1 ∧ W i i = natural t) ∧
    6 ≤ siteDist (W i (i+1)) (natural s) + siteDist (W i (i+1)) (W i i) := by
  have seed := T.seed i
  have two : chords (pairing i) (fill s (W i))=2 := by omega
  let U := W i
  have starLow (z : Site n m) : 6 ≤ star (fill s U) z := by
    have h := (T.seed_filter i).2.2.1 z
    rw [two] at h
    exact h
  have trial (z : Site n m) : PairScan.Trial s (U i) (U (i+1)) (U (i+2)) z := by
    have area := star_cyclic s U i z
    refine ⟨area ▸ starLow z,?_⟩
    intro six
    have cost : star (fill s U) z = 6 := area.trans six
    have slack : S.price U + (star (fill s U) z : ℤ) = 2 := by rw [cost]; change S.price (W i) + 6 = 2; omega
    have slots (a b c : Fin 3) (ba : b≠a) (ca : c≠a) :
        ThreeScan.Slot (ThreeScan.Own s z) (siteDist z (U a)) (siteDist z (U b)) (siteDist z (U c)) ∧
        PairScan.FourSlot (siteDist z (natural s)) (siteDist z (U a)) (siteDist z (U b)) (siteDist z (U c)) := by
      constructor
      · intro three
        obtain ⟨sides,owner⟩ := three_at_two S law U z a three slack
        exact ⟨sides b ba,sides c ca,owner⟩
      · intro four
        obtain ⟨owner,sides⟩ := S.gate_at_two dual U z a four slack
        exact ⟨owner,sides b ba,sides c ca⟩
    have a := slots i (i+1) (i+2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have b := slots (i+1) i (i+2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have c := slots (i+2) i (i+1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩
  rw [chord_cyclic] at two
  have together := PairScan.equal_tails s _ _ _ two (trial _) (trial _) (trial _) (trial _) (trial _)
  have far := starLow (U (i+1))
  rw [star_cyclic s U i] at far
  change W i (i+1) = W i (i+2) at together
  rw [← together,(siteDist_eq_zero _ _).mpr rfl,Nat.add_zero] at two
  change 6 ≤ siteDist (W i (i+1)) (natural s) + siteDist (W i (i+1)) (W i i) +
    siteDist (W i (i+1)) (W i (i+1)) + siteDist (W i (i+1)) (W i (i+2)) at far
  rw [← together,(siteDist_eq_zero _ _).mpr rfl,Nat.add_zero] at far
  refine ⟨together,?_,far⟩
  cases s <;> cases h : W i i <;> simp_all [natural,siteDist,leftPrice,rightPrice,dist] <;>
    split at two <;> simp_all

end Multiflow.DoubleClique.Island.ExteriorPrice
