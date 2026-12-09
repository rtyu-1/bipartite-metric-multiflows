import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTest
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNormalForm

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
open SingleArm SitePrice JointCheck
variable {n m : ℕ}

open private starBound_sound fees from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMeetCheck
open private barrier_chord natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

private theorem gap_sound {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Row n m) (i : Fin 3) :
    gap (chords (pairing i) (fill s U)) ≤ S.price U := by
  rcases S.split_cost_gap hn hm dual U i with ⟨h,x,rfl⟩|h
  · rw [barrier_chord,h]; decide
  · unfold gap; split <;> omega

private theorem base_sound {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (U : Row n m) (i : Fin 3) : base s (entries i U) ≤ S.price U := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  obtain ⟨a,b,c⟩ := fees s i U
  simp only [fee₀,fee₁,fee₂] at a b c
  have ha : siteDist (natural s) (entries i U).1 + siteDist (entries i U).2.1 (entries i U).2.2 =
      chords (pairing i) (fill s U) := by omega
  have hb : siteDist (natural s) (entries i U).2.1 + siteDist (entries i U).2.2 (entries i U).1 =
      chords (pairing (i+1)) (fill s U) := by omega
  have hc : siteDist (natural s) (entries i U).2.2 + siteDist (entries i U).1 (entries i U).2.1 =
      chords (pairing (i+2)) (fill s U) := by omega
  simp only [base,ha,hb,hc,max_le_iff]
  exact ⟨⟨gap_sound S hn hm dual U _,gap_sound S hn hm dual U _,gap_sound S hn hm dual U _⟩,
    starBound_sound T i U _,starBound_sound T i U _⟩

/-- Conditional only on the rowwise numerical check. The extra three
eligible witnesses are the meets of pairs of natural split barriers. -/
theorem inequality_of_check {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i : Fin 3) (c b d : Terminal n m) (U : Row n m)
    (hx : S.price (barrierRow s c i) = -2)
    (hy : S.price (barrierRow s b (i+1)) = -2)
    (hz : S.price (barrierRow s d (i+2)) = -2)
    (hc : check s c b d (entries i U)) (z : Site n m) :
    0 ≤ 2*S.price U + (2*siteDist z (natural s) + siteDist z (U i) +
      siteDist z (U (i+1)) + siteDist z (U (i+2)) : ℕ) := by
  let X := barrierRow s c i
  let Y := barrierRow s b (i+1)
  let Z := barrierRow s d (i+2)
  have first (t u : Terminal n m) (j k : Fin 3) :
      pairRows join (barrierRow s t j) (barrierRow s u k) = barrierRow s t j := by
    funext l; by_cases h : j=l <;> simp [pairRows,barrierRow,barrier,h,natural_join]
  have cheap (t u : Terminal n m) (j k : Fin 3) (ta : S.price (barrierRow s t j) = -2)
      (ub : S.price (barrierRow s u k) = -2) :
      S.price (pairRows meet (barrierRow s t j) (barrierRow s u k)) ≤ -2 := by
    have h := S.uncross (barrierRow s t j) (barrierRow s u k)
    rw [first,first,ta,ub] at h
    omega
  have hX : entries i X = (natural s,natural c,natural c) := by
    fin_cases i <;> simp [X,entries,barrierRow,barrier]
  have hY : entries i Y = (natural b,natural s,natural b) := by
    fin_cases i <;> simp [Y,entries,barrierRow,barrier]
  have hZ : entries i Z = (natural d,natural d,natural s) := by
    fin_cases i <;> simp [Z,entries,barrierRow,barrier]
  have bound (V : Row n m) (low : S.price V ≤ -2) :
      costTest s (entries i U) (entries i V) ≤ 2*(S.price U-2) := by
    have h := S.uncross U V
    have m := base_sound S hn hm dual (pairRows meet U V) i
    have j := base_sound S hn hm dual (pairRows join U V) i
    have k := base_sound S hn hm dual (pairRows join V U) i
    change 2*base s (entries i (pairRows meet U V)) + base s (entries i (pairRows join U V)) +
      base s (entries i (pairRows join V U)) ≤ 2*(S.price U-2)
    omega
  have h := matching_le s (entries i U) z
  change matching s (entries i U) ≤ 2*siteDist z (natural s) + siteDist z (U i) +
    siteDist z (U (i+1)) + siteDist z (U (i+2)) at h
  have lm := base_sound S hn hm dual U i
  unfold check at hc
  simp only [← hX,← hY,← hZ] at hc
  have tx := bound X hx.le
  have ty := bound Y hy.le
  have tz := bound Z hz.le
  have txy := bound _ (cheap _ _ _ _ hx hy)
  have txz := bound _ (cheap _ _ _ _ hx hz)
  have tyz := bound _ (cheap _ _ _ _ hy hz)
  change costTest s (entries i U) (pair meet (entries i X) (entries i Y)) ≤ _ at txy
  change costTest s (entries i U) (pair meet (entries i X) (entries i Z)) ≤ _ at txz
  change costTest s (entries i U) (pair meet (entries i Y) (entries i Z)) ≤ _ at tyz
  omega

end Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
