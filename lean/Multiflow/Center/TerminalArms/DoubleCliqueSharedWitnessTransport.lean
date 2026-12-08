import Multiflow.Center.NeighborLabels.DoubleCliqueAdjacentArmTransport

/-! An exact shared witness at distinct same-bank neighbors cannot
nominate the opposite bank when the near nonshared edges have slack. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

/-- Reinserting the far center at its nomination gives a near row with
price at most minus four and a chord of length two, violating the split
gap. The two deficits refer to the same original flow. -/
theorem SingleArm.shared_opposite_deficit_ne_two (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) (i h : Fin 3)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) (y : Terminal n m)
    (st : dist s t=2) (ty : dist t y=1) (sharp : T.price (barrierRow t y h) = -2)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (spare : ∀ p, p≠i → load F (D.arm (port p)) < B.c (D.arm (port p))) :
    T.deficit F (barrierRow t y h) ≠ 2 := by
  intro tight
  let U := neighborRow i (natural y) (natural t)
  have up := S.shared_neighbor_transport T i h across back (natural y) sharp F valid sat tight spare (natural y)
  rw [natural_distance,st,natural_distance,ty,natural_self] at up
  have sy : dist s y=1 := by
    cases s <;> cases t <;> cases y <;> simp only [dist] at st ty ⊢ <;> split_ifs at * <;> simp_all
  have ports := (by decide +kernel : ∀ i : Fin 3, i≠i+1 ∧ i≠i+2) i
  have chord : chords (pairing i) (fill s U) = 2 := by
    simp [chord_cyclic,U,neighborRow,ports.1,ports.2,natural_self,natural_distance,sy]
  rcases S.split_cost_gap hn hm dual U i with ⟨low,_⟩|gap
  · change S.price U ≤ _ at up
    omega
  · rw [chord] at gap
    change S.price U ≤ _ at up
    omega
end Karzanov.DoubleClique.Island.ExteriorPrice
