import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointBranches
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointPhysical

/-! Exclude the entire center-ended minus-four witness family by comparing
with the actual sharp witness on the next port of the same star. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem second_chord (i : Fin 3) (V : Row n m) :
    secondFee s (entries i V) = -2 - (chords (pairing (i+1)) (fill s V) : ℤ) := by
  rw [chord_cyclic]
  fin_cases i <;> simp [secondFee,entries,siteDist_symm]
  exact siteDist_symm _ _

private theorem natural_far {x : Site n m} (bound : 6 ≤ siteDist x (natural s) + siteDist x .center) :
    ∃ c : Terminal n m, x=natural c ∧ dist s c=2 := by
  cases s with
  | inl a =>
    cases x with
    | center | right => simp [natural,siteDist,rightPrice] at bound
    | left c => refine ⟨.inl c,rfl,?_⟩; simp [dist]; by_contra eq; simp_all [natural,siteDist,leftPrice]
    | midpoint i j => simp [natural,siteDist,leftPrice] at bound; split at bound <;> contradiction
  | inr a =>
    cases x with
    | center | left => simp [natural,siteDist,leftPrice] at bound
    | right c => refine ⟨.inr c,rfl,?_⟩; simp [dist]; by_contra eq; simp_all [natural,siteDist,rightPrice]
    | midpoint i j => simp [natural,siteDist,rightPrice] at bound; split at bound <;> contradiction

/-- Every surviving witness has a zero chord: either its own port is the
true root, or the other two labels coincide. -/
theorem SingleArm.sharp_zero_chord (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (j : Fin 3) :
    W j (j+1) = W j (j+2) ∨ W j j = natural s := by
  by_cases four : S.price (W j) = -4
  · exact Or.inl (S.minus_four_shape dual law T j four).1
  have low := S.seed_floor_four dual law T j
  have seed := T.seed j
  rw [chord_cyclic] at seed
  by_cases eq : W j (j+1) = W j (j+2)
  · exact Or.inl eq
  · right
    have d := mt (siteDist_eq_zero _ _).mp eq
    exact ((siteDist_eq_zero _ _).mp (by omega)).symm

/-- No sharp row at price minus four can put the center on its own port.
The second witness is arbitrary; only its physical sharpness is used. -/
theorem SingleArm.minus_four_opposite (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3)
    (h : S.price (W i) = -4) : ∃ b : Terminal n m, dist s b=1 ∧ W i i=natural b := by
  obtain ⟨equal,cen|op,far⟩ := S.minus_four_shape dual law T i h
  · rw [cen] at far
    obtain ⟨c,xc,sep⟩ := natural_far far
    let A := W i
    let B' := W (i+1)
    let X := entries i A
    let Y := entries i B'
    have fix : X=(.center,natural c,natural c) := by
      change (W i i,W i (i+1),W i (i+2))=_
      rw [cen,←equal,xc]
    have cost : S.price B'=secondFee s Y := by rw [second_chord]; exact T.seed _
    have fits := (low_sound S dual law i B').trans_eq cost
    have value (Z : Row n m) : known s X Y (secondFee s Y) (entries i Z) ≤ S.price Z := by
      unfold known
      split
      next eq => have ez : Z=B' := entries_inj i eq; rw [ez,← cost]
      next =>
        split
        next eq => have ez : Z=A := entries_inj i eq; rw [ez]; exact h.ge
        next => exact low_sound S dual law i Z
    have M := value (pairRows meet A B')
    have L := value (pairRows join A B')
    have R := value (pairRows join B' A)
    have joint := T.uncross A B'
    change 2*S.price (pairRows meet A B') + S.price (pairRows join A B') + S.price (pairRows join B' A) ≤ 2*(S.price A + S.price B') at joint
    have budget : consistent s X Y := by
      change 2*known s X Y (secondFee s Y) (entries i (pairRows meet A B')) +
        known s X Y (secondFee s Y) (entries i (pairRows join A B')) +
        known s X Y (secondFee s Y) (entries i (pairRows join B' A)) ≤ 2*(-4+secondFee s Y)
      change S.price A = -4 at h
      omega
    rw [fix] at budget
    have form := S.sharp_zero_chord dual law T (i+1)
    have good : Y.1=Y.2.2 ∨ Y.2.1=natural s := by
      rcases form with q|q
      · left
        fin_cases i <;> exact q.symm
      · exact Or.inr q
    exact (incompatible_branches s c Y.1 Y.2.1 Y.2.2 sep good fits budget).elim
  · exact op

end Multiflow.DoubleClique.Island.ExteriorPrice
