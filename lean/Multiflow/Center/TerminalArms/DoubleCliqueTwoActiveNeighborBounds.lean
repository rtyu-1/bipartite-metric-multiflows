import Multiflow.Model.Duality.DoubleCliquePotentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Add the two nonshared split deficits before bounding a physical turn.
Only the two nomination distances and the ordered terminal restrictions
at the shared and terminal ports enter the five estimates. -/
namespace Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds
variable {n m : ℕ}

/-- Terminal distance in the real-valued exterior invoice. -/
abbrev rd (a b : Terminal n m) : ℝ := dist a b

theorem sym (a b : Terminal n m) : rd a b = rd b a := by
  cases a <;> cases b <;> simp [rd,dist,eq_comm]

theorem tri (a b c : Terminal n m) : rd a c ≤ rd a b + rd b c := by
  have h := siteDist_triangle (natural a) (natural b) (natural c)
  simp only [natural_distance] at h
  exact_mod_cast (show dist a c ≤ dist a b + dist b c by omega)

theorem zero (a : Terminal n m) : rd a a = 0 := by cases a <;> simp [rd,dist]

theorem across (s c t : Terminal n m) (same : dist s c=2) (opp : dist s t=1) : rd c t=1 := by
  cases s <;> cases c <;> cases t <;> simp only [rd,dist] at * <;> split_ifs at * <;> simp_all

/-- The sum of the two exterior bounds for directed terminal ends u,v.
Each port contributes the two labels of the two split witnesses. -/
def reward (u v a b c d : Terminal n m) : ℝ :=
  8-2*(rd u a + rd u b + rd v c + rd v d)

theorem reverse (u v a b c d : Terminal n m) :
    reward u v a b c d = reward v u c d a b := by unfold reward; ring

theorem arm_left (t y v : Terminal n m) (two : rd t v=2) :
    reward t v t t t y ≤ 2*rd t y := by
  have h := tri t y v
  rw [sym y v,two] at h
  simp only [reward,zero,zero_add,sym v t,two]
  linarith

theorem arm_right (t x v : Terminal n m) (two : rd t v=2) :
    reward t v t t x t ≤ 2*rd t x := by
  have h := arm_left t x v two
  unfold reward at *
  linarith only [h]

theorem shared_left (s c t x y : Terminal n m) (same : dist s c=2) (opp : dist s t=1) :
    reward s c x y t y ≤ 4-2*rd t x := by
  have a := tri s y c
  rw [sym y c] at a
  have b := tri t s x
  rw [sym t s] at b
  have sc : rd s c=2 := by exact_mod_cast same
  have st : rd s t=1 := by exact_mod_cast opp
  unfold reward
  linarith only [a,b,sc,st,across s c t same opp]

theorem shared_right (s c t x y : Terminal n m) (same : dist s c=2) (opp : dist s t=1) :
    reward s c x y x t ≤ 4-2*rd t y := by
  have h := shared_left s c t y x same opp
  unfold reward at *
  linarith only [h]

theorem outer (u v t x y : Terminal n m) :
    reward u v t y x t ≤ 8-2*rd t x-2*rd t y := by
  have a := tri t u y
  have b := tri t v x
  rw [sym t u] at a
  rw [sym t v] at b
  unfold reward
  linarith only [a,b]

/-- Roles 0 through 3 are the true arm, shared port, and the two free
ports. The two coordinates give the labels of the two sharp barriers. -/
def pinPair (t x y : Terminal n m) (l : Fin 4) : Terminal n m × Terminal n m :=
  if l=0 then (t,t) else if l=1 then (x,y) else if l=2 then (t,y) else (x,t)

def turnTable (armShared armLeft armRight sharedLeft sharedRight outer : ℝ) (l r : Fin 4) : ℝ :=
  if (l=0 ∧ r=2) ∨ (r=0 ∧ l=2) then armLeft else
  if (l=0 ∧ r=3) ∨ (r=0 ∧ l=3) then armRight else
  if (l=1 ∧ r=2) ∨ (r=1 ∧ l=2) then sharedLeft else
  if (l=1 ∧ r=3) ∨ (r=1 ∧ l=3) then sharedRight else
  if (l=2 ∧ r=3) ∨ (r=2 ∧ l=3) then outer else armShared

def turnWeight (p q : ℝ) : Fin 4 → Fin 4 → ℝ :=
  turnTable 8 (2*q) (2*p) (4-2*p) (4-2*q) (8-2*p-2*q)

theorem turnWeight_symm (p q : ℝ) (l r : Fin 4) :
    turnWeight p q l r=turnWeight p q r l := by
  fin_cases l <;> fin_cases r <;> rfl

set_option maxHeartbeats 1200000 in
/-- Bounds for both directions of every physical turn. The arbitrary
u,v case at the two free ports uses only the triangle inequality. -/
theorem weighted_turn (s c t x y u v : Terminal n m) (l r : Fin 4) (ne : l≠r)
    (two : rd u v=2) (sc : dist s c=2) (st : dist s t=1)
    (aIn : l=0 → u=t) (aOut : r=0 → v=t)
    (shIn : l=1 → u=s ∧ v=c) (shOut : r=1 → u=c ∧ v=s) :
    reward u v (pinPair t x y l).1 (pinPair t x y l).2
      (pinPair t x y r).1 (pinPair t x y r).2 ≤ turnWeight (rd t x) (rd t y) l r := by
  have low (a b : Terminal n m) : 0 ≤ rd a b := Nat.cast_nonneg _
  have no (u v a b c d : Terminal n m) : reward u v a b c d≤8 := by
    unfold reward; linarith only [low u a,low u b,low v c,low v d]
  fin_cases l <;> fin_cases r
  · exact False.elim (ne rfl)
  · exact no ..
  · have eu := aIn rfl
    subst u
    exact arm_left t y v two
  · have eu := aIn rfl
    subst u
    exact arm_right t x v two
  · exact no ..
  · exact False.elim (ne rfl)
  · obtain ⟨eu,ev⟩ := shIn rfl
    subst u v
    exact shared_left _ _ _ _ _ sc st
  · obtain ⟨eu,ev⟩ := shIn rfl
    subst u v
    exact shared_right _ _ _ _ _ sc st
  · have ev := aOut rfl
    subst v
    change reward u t _ _ _ _ ≤ _
    rw [reverse]
    exact arm_left t y u ((sym t u).trans two)
  · obtain ⟨eu,ev⟩ := shOut rfl
    subst u v
    rw [reverse]
    exact shared_left _ _ _ _ _ sc st
  · exact False.elim (ne rfl)
  · exact outer ..
  · have ev := aOut rfl
    subst v
    change reward u t _ _ _ _ ≤ _
    rw [reverse]
    exact arm_right t x u ((sym t u).trans two)
  · obtain ⟨eu,ev⟩ := shOut rfl
    subst u v
    rw [reverse]
    exact shared_right _ _ _ _ _ sc st
  · rw [reverse]
    exact outer ..
  · exact False.elim (ne rfl)

/-- The five explicit coefficients have total bill at most four on
the physical turn polytope. The four nomination-distance cases follow
directly from its two port capacity inequalities and z ≤ 1/4. -/
theorem invoice (p q a h z : ℝ) (dp : p=1 ∨ p=2) (dq : q=1 ∨ q=2)
    (top : z≤1/4) (low : 1/2+z≤a+h) (high : a+h≤1-z) :
    a*(2*q) + (1-a)*(2*p) + h*(4-2*p) + (1/2-h)*(4-2*q) + z*(8-2*p-2*q) ≤ 4 := by
  rcases dp with rfl|rfl <;> rcases dq with rfl|rfl <;> linarith

end Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds
