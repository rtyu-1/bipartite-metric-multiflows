import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorStrongSplit
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUnitChordPair

/-! A minus-three row cannot have a natural terminal at its repeated
remote ports. The witness on the next port violates a single uncrossing. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice JointCheck
variable {n m : ℕ}

open private fees from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMeetCheck

/-- For a minus-three sharp witness, the common remote site is a midpoint. -/
theorem SingleArm.minus_three_midpoint_tail {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) {W : Fin 3 → Row n m}
    (T : Table s W S.price) (i : Fin 3) (price : S.price (W i) = -3) :
    ∃ a b, W i (i+1) = .midpoint a b := by
  obtain ⟨adj,tie,far⟩ := S.minus_three_repeated dual (PriceThree.exterior_three_owner B dual) T i price
  have noNatural (t : Terminal n m) (eq : W i (i+1) = natural t) : False := by
    let j := i+1
    let k := i+2
    have ij : i≠j := by fin_cases i <;> decide
    have ik : i≠k := by fin_cases i <;> decide
    have jk : j≠k := by fin_cases i <;> decide
    have j1 : j+1 = k := by fin_cases i <;> rfl
    have j2 : j+2 = i := by fin_cases i <;> rfl
    obtain ⟨ytie,shape⟩ := S.sharp_rows_repeated hn hm dual T j
    rw [j1,j2] at ytie
    have near : siteDist (natural s) (W j j) ≤ 1 := by
      rcases shape with ⟨_,h⟩ | ⟨_,h,_⟩
      · rw [h,natural_self]; decide
      · exact h.le
    have yfee := (T.seed j).trans ((fees s i (W j)).2.1.symm)
    change S.price (W j) = fee₁ s (W j i,W j j,W j k) at yfee
    have fits := strongLow_at_ports S hn hm dual i j k ij ik jk (W j)
    have joint := strongPair_at_ports S hn hm dual T i j k ij ik jk (W i) (W j)
    have x₂ : W i j = natural t := eq
    have x₃ : W i k = natural t := tie.symm.trans eq
    rw [ytie] at yfee fits joint
    rw [yfee] at fits joint
    rw [x₂,x₃,price] at joint
    exact no_natural_tail s t _ _ _ (eq ▸ far) adj near fits joint
  cases h : W i (i+1) with
  | center => cases s <;> simp [h,natural,siteDist,leftPrice,rightPrice] at far
  | left a => exact (noNatural (.inl a) h).elim
  | right b => exact (noNatural (.inr b) h).elim
  | midpoint a b => exact ⟨a,b,rfl⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
