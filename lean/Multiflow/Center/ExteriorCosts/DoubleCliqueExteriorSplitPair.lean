import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMinusFourSurvivors
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPairBounds

/-! Realize both ordered pair tests on the same physical star. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private def flip (X : Triple n m) : Triple n m := (X.2.2,X.2.1,X.1)

private theorem test_flip (s : Terminal n m) (X : Triple n m) (z : Site n m) :
    test s (flip X) z = test s X z := by
  have turn (o : Bool) (a b c : ℕ) : misturn o a b c = misturn o a c b := by
    unfold misturn
    rw [Bool.or_comm (b>1) (c>1)]
  have bad (o : Bool) (a b c : ℕ) :
      (c==4 || b==4 || a==4 || misturn o c b a || misturn o b c a || misturn o a c b) =
      (a==4 || b==4 || c==4 || misturn o a b c || misturn o b a c || misturn o c a b) := by
    rw [turn o c b a,turn o b c a,turn o a c b]
    ac_rfl
  unfold test
  dsimp only [flip]
  rw [bad]
  congr 1
  · congr 1
    congr 1
    ac_rfl
  · congr 1
    ac_rfl

private theorem low_flip (s : Terminal n m) (X : Triple n m) : low s (flip X) = low s X := by
  simp only [low,test_flip]
  dsimp only [flip]
  ac_rfl

private theorem orders : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (j=i+1 ∧ k=i+2) ∨ (j=i+2 ∧ k=i+1) := by decide +kernel

theorem low_at_ports (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (U : Row n m) :
    low s (U i,U j,U k) ≤ S.price U := by
  rcases orders i j k ij ik jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact low_sound S dual law i U
  · have eq : (U i,U (i+2),U (i+1)) = flip (entries (i+1) U) := by fin_cases i <;> rfl
    rw [eq,low_flip]
    exact low_sound S dual law _ U

private theorem split_pair_constraints (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (first : S.price (W i) = -4) :
    let X := (W i i,W i j,W i k)
    let Y := (W j i,W j j,W j k)
    (Y.1=Y.2.2 ∨ Y.2.1=natural s) ∧ -4 ≤ secondFee s Y ∧
      low s Y ≤ secondFee s Y ∧ splitConsistent s X Y := by
  let read (U : Row n m) : Triple n m := (U i,U j,U k)
  let A := W i
  let B' := W j
  let X := read A
  let Y := read B'
  have inj : Function.Injective read := by
    intro U V eq
    have ea := congrArg Prod.fst eq
    have eb := congrArg (fun x : Triple n m => x.2.1) eq
    have ec := congrArg (fun x : Triple n m => x.2.2) eq
    have cover : ∀ i j k l : Fin 3, i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k := by decide +kernel
    funext l
    rcases cover i j k l ij ik jk with rfl|rfl|rfl
    · exact ea
    · exact eb
    · exact ec
  have cost (U : Row n m) : secondFee s (read U) = -2 - (chords (pairing j) (fill s U) : ℤ) := by
    rw [chord_cyclic]
    rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [secondFee,read,siteDist_symm]
  have lower (U : Row n m) : low s (read U) ≤ S.price U := low_at_ports S dual law i j k ij ik jk U
  have fee : S.price B' = secondFee s Y := (T.seed j).trans (cost B').symm
  have nextShape : Y.1=Y.2.2 ∨ Y.2.1=natural s := by
    rcases S.sharp_zero_chord dual law T j with tied | root
    · left
      rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact tied
      · exact tied.symm
    · exact Or.inr root
  have priceFloor := S.seed_floor_four dual law T j
  refine ⟨nextShape,priceFloor.trans_eq fee,(lower B').trans_eq fee,?_⟩
  have bound (U : Row n m) : splitKnown s X Y (read U) ≤ S.price U := by
    unfold splitKnown
    split
    next eq => have h : U=B' := inj eq; rw [h,fee]
    next =>
      split
      next eq => have h : U=A := inj eq; rw [h]; exact first.ge
      next =>
        refine max_le (lower U) ?_
        rw [cost]
        have h := T.split U j
        unfold roundUp at h
        omega
  have hm := bound (pairRows meet A B')
  have hl := bound (pairRows join A B')
  have hr := bound (pairRows join B' A)
  have joint := T.uncross A B'
  change 2 * splitKnown s X Y (read (pairRows meet A B')) +
    splitKnown s X Y (read (pairRows join A B')) +
    splitKnown s X Y (read (pairRows join B' A)) ≤ 2 * (-4 + secondFee s Y)
  change S.price A = -4 at first
  omega

/-- A minus-four witness must repeat a distinct same-side natural root c.
For each other split, the remote labels repeat either c or the opposite
root b selected by the first witness. In the latter case its own pin is
the true root. Both tests refer to the same three physical minimizers. -/
theorem SingleArm.minus_four_companions (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3) (first : S.price (W i) = -4) :
    ∃ b c : Terminal n m, dist s b = 1 ∧ dist s c = 2 ∧
      entries i (W i) = (natural b,natural c,natural c) ∧
      ∀ j k : Fin 3, i≠j → i≠k → j≠k →
        companionRow s b (natural c) (W j i,W j j,W j k) := by
  obtain ⟨b,op,root,tied,alternatives⟩ := S.minus_four_survivors dual law T i first
  have atFirst : entries i (W i) = (natural b,W i (i+1),W i (i+1)) := by
    simp only [entries,root,tied]
  rcases alternatives with ⟨c,label,same⟩ | ⟨mid,fs,fb⟩
  · rw [label] at atFirst
    refine ⟨b,c,op,same,atFirst,?_⟩
    intro j k ij ik jk
    obtain ⟨shape,floorBound,fits,joint⟩ := split_pair_constraints S dual law T i j k ij ik jk first
    have labels : W i j = natural c ∧ W i k = natural c := by
      rcases orders i j k ij ik jk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [← tied,label,and_self]
    rw [root,labels.1,labels.2] at joint
    exact JointCheck.filter_natural s b c _ _ _ op same shape floorBound fits joint
  · obtain ⟨shape,floorBound,fits,joint⟩ := split_pair_constraints S dual law T i (i+1) (i+2)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) first
    rw [root,← tied] at joint
    cases h : W i (i+1) with
    | center | left | right => simp [h,midIndicator] at mid
    | midpoint a d =>
      rw [h] at fs fb joint
      exact (JointCheck.filter_midpoint s b a d _ _ _ op fs fb shape floorBound fits joint).elim

end Multiflow.DoubleClique.Island.ExteriorPrice
