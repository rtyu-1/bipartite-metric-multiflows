import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUnitChord
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorThreeFloor

/-! Excluding the remote unit chord using the split witness at its midpoint. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice SingleArm JointCheck
variable {n m : ℕ}

open private no_remote from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUnitChord
open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord

theorem SingleArm.minus_three_shape {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3)
    (price : S.price (W i) = -3) :
    UnitChord s (W i i) (W i (i+1)) (W i (i+2)) := by
  have exactFee := T.seed i
  rw [price,chord_cyclic] at exactFee
  apply unit_chord_of_tests
  · omega
  · exact (low_sound S dual law i (W i)).trans_eq price

open private orders from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPair

/-- A second physical split at the midpoint end excludes a remote unit
chord. Every sharp row of price minus three therefore has equal remote
labels. The selected port is a midpoint incident with the true root. -/
theorem SingleArm.minus_three_repeated {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3)
    (price : S.price (W i) = -3) :
    siteDist (natural s) (W i i) = 1 ∧ W i (i+1) = W i (i+2) ∧
      3 ≤ siteDist (natural s) (W i (i+1)) := by
  rcases S.minus_three_shape dual law T i price with good | ⟨own,adj,rads⟩
  · exact good
  exfalso
  have reject (j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (far : siteDist (natural s) (W i k) = 4) (touch : siteDist (W i j) (W i k) = 1) : False := by
    let read (U : Row n m) : Triple n m := (U i,U j,U k)
    let X := read (W i)
    let Y := read (W j)
    have ownFee : secondFee s Y = S.price (W j) := by
      rw [T.seed j,chord_cyclic]
      rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [Y,read,secondFee,siteDist_symm]
    have shape : Y.1 = Y.2.2 ∨ Y.2.1 = natural s := by
      rcases S.sharp_zero_chord dual law T j with tie | hit
      · left
        rcases orders j i k ij.symm jk ik with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact tie
        · exact tie.symm
      · exact Or.inr hit
    have lower (U : Row n m) : low s (read U) ≤ S.price U :=
      low_at_ports S dual law i j k ij ik jk U
    have bounds (U : Row n m) : JointCheck.nextBound s Y (read U) ≤ S.price U := by
      unfold JointCheck.nextBound
      split
      next eq =>
        have id : U = W j := by
          have a := congrArg Prod.fst eq
          have b := congrArg (fun z : Triple n m => z.2.1) eq
          have c := congrArg (fun z : Triple n m => z.2.2) eq
          have cover : ∀ i j k l : Fin 3, i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k := by decide +kernel
          funext l
          rcases cover i j k l ij ik jk with rfl | rfl | rfl
          · exact a
          · exact b
          · exact c
        rw [id,ownFee]
      next => exact lower U
    have hm := bounds (pairRows SitePrice.meet (W i) (W j))
    have hl := bounds (pairRows SitePrice.join (W i) (W j))
    have hr := bounds (pairRows SitePrice.join (W j) (W i))
    have joint := T.uncross (W i) (W j)
    have pass : JointCheck.nextPass s X Y := by
      change 2 * JointCheck.nextBound s Y (read (pairRows SitePrice.meet (W i) (W j))) +
        JointCheck.nextBound s Y (read (pairRows SitePrice.join (W i) (W j))) +
        JointCheck.nextBound s Y (read (pairRows SitePrice.join (W j) (W i))) ≤ 2 * (-3 + secondFee s Y)
      omega
    have labels : X = (natural s,W i j,W i k) := by simp [X,read,own]
    exact no_remote s _ _ Y far touch shape ((lower (W j)).trans_eq ownFee.symm) (labels ▸ pass)
  rcases rads with ⟨far,_⟩ | ⟨_,far⟩
  · apply reject (i+2) (i+1) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) far
    simpa only [siteDist_symm (W i (i+2))] using adj
  · exact reject (i+1) (i+2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) far adj

/-- On every sharp split the two remote ports have a common label.
The selected port is either the true root or an incident midpoint. -/
theorem SingleArm.sharp_rows_repeated {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3) :
    W i (i+1) = W i (i+2) ∧
      ((S.price (W i) = -2 ∧ W i i = natural s) ∨
       (S.price (W i) = -3 ∧ siteDist (natural s) (W i i) = 1 ∧
         3 ≤ siteDist (natural s) (W i (i+1)))) := by
  rcases S.sharp_price_cases hn hm dual T i with ⟨price,x,eq⟩ | ⟨price,_⟩
  · have h₁ : i ≠ i+1 := by fin_cases i <;> decide
    have h₂ : i ≠ i+2 := by fin_cases i <;> decide
    exact ⟨by simp [eq,barrier,h₁,h₂],Or.inl ⟨price,by simp [eq,barrier]⟩⟩
  · obtain ⟨sel,tie,far⟩ := S.minus_three_repeated dual (PriceThree.exterior_three_owner B dual) T i price
    exact ⟨tie,Or.inr ⟨price,sel,far⟩⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
