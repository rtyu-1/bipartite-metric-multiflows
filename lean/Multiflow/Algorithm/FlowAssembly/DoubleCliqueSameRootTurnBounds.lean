import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborBounds

/-! When the receiving root equals the source root, the shared exterior
fragment starts at that same root. Each turn between the shared and a
free port then costs four more than in the opposite-root comparison. -/
namespace Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds
variable {n m : ℕ}

abbrev sameRootWeight (p q : ℝ) : Fin 4 → Fin 4 → ℝ :=
  turnTable 8 (2*q) (2*p) (-2*p) (-2*q) (8-2*p-2*q)

private theorem shared_same (s c x y : Terminal n m) (same : dist s c=2) :
    reward s c x y s y ≤ -2*rd s x := by
  have h := tri s y c
  rw [sym y c] at h
  have sc : rd s c = 2 := by exact_mod_cast same
  unfold reward
  rw [sym c s]
  linarith only [h,sc]

theorem weighted_same_root (s c x y u v : Terminal n m) (l r : Fin 4) (lr : l≠r)
    (two : rd u v=2) (sc : dist s c=2)
    (aIn : l=0 → u=s) (aOut : r=0 → v=s)
    (shIn : l=1 → u=s ∧ v=c) (shOut : r=1 → u=c ∧ v=s) :
    reward u v (pinPair s x y l).1 (pinPair s x y l).2 (pinPair s x y r).1 (pinPair s x y r).2 ≤
      sameRootWeight (rd s x) (rd s y) l r := by
  have other : reward s c x y x s ≤ -2*rd s y := by
    have h := shared_same s c y x sc
    unfold reward at *
    linarith only [h]
  have no (a b c d : Terminal n m) : reward u v a b c d ≤ 8 := by
    unfold reward
    have nn (a b : Terminal n m) : 0 ≤ rd a b := Nat.cast_nonneg _
    linarith only [nn u a,nn u b,nn v c,nn v d]
  fin_cases l <;> fin_cases r
  · exact (lr rfl).elim
  · exact no ..
  · obtain rfl := aIn rfl
    exact arm_left _ _ _ two
  · obtain rfl := aIn rfl
    exact arm_right _ _ _ two
  · exact no ..
  · exact (lr rfl).elim
  · obtain ⟨rfl,rfl⟩ := shIn rfl
    exact shared_same _ _ _ _ sc
  · obtain ⟨rfl,rfl⟩ := shIn rfl
    exact other
  · have ev := aOut rfl
    subst v
    rw [reverse]
    exact arm_left _ _ _ ((sym _ _).trans two)
  · obtain ⟨rfl,rfl⟩ := shOut rfl
    rw [reverse]
    exact shared_same _ _ _ _ sc
  · exact (lr rfl).elim
  · exact outer ..
  · have ev := aOut rfl
    subst v
    rw [reverse]
    exact arm_right _ _ _ ((sym _ _).trans two)
  · obtain ⟨rfl,rfl⟩ := shOut rfl
    rw [reverse]
    exact other
  · rw [reverse]
    exact outer ..
  · exact (lr rfl).elim

theorem same_root_invoice (p q a h z : ℝ) (dp : p=1 ∨ p=2) (dq : q=1 ∨ q=2)
    (top : z≤1/4) (low : 1/2+z≤a+h) (high : a+h≤1-z) :
    a*(2*q) + (1-a)*(2*p) + h*(-2*p) + (1/2-h)*(-2*q) + z*(8-2*p-2*q) ≤ 2 := by
  linarith only [invoice p q a h z dp dq top low high]

end Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds
