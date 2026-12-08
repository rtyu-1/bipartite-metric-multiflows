import Multiflow.Center.Forks.DoubleCliqueCenterProgressProfiles

/-! Receiver inequality on an arbitrary physical single-arm star, for
either color and arbitrary terminal part sizes. Two tight rows, a common
corner-flow lower bound, parity and centered submodularity suffice. -/
namespace Karzanov.DoubleClique.Island.CenterProgress.Receiver
open SitePrice ExteriorPrice
variable {n m : ℕ}

def height (s : Terminal n m) : Site n m → ℤ
  | .center => 0
  | .left _ => match s with | .inl _ => 0 | .inr _ => 2
  | .right _ => match s with | .inl _ => 2 | .inr _ => 0
  | .midpoint _ _ => 1

private theorem meet_join_roots (s t : Terminal n m) (far : dist s t = 2) :
    meet (natural s) (natural t) = .center ∧ meet (natural t) (natural s) = .center := by
  cases s <;> cases t <;> simp_all [dist, natural, meet] <;>
    exact Ne.symm far

private theorem join_root (s : Terminal n m) (y : Site n m) : join (natural s) y = natural s := by
  cases s <;> rfl

private theorem join_center (x : Site n m) : join x .center = x := by cases x <;> rfl
private theorem center_join (x : Site n m) : join .center x = x := rfl
private theorem meet_center (x : Site n m) : meet x .center = .center := by cases x <;> rfl

private theorem unroll (op : Site n m → Site n m → Site n m) (a b c x y z : Site n m) :
    ExteriorPrice.SingleArm.pairRows op ![a,b,c] ![x,y,z] = ![op a x,op b y,op c z] := by
  funext i; fin_cases i <;> rfl

private theorem root_rad (s : Terminal n m) : siteDist (natural s) .center = 2 := by
  cases s <;> rfl

/-- The single join recurrence implies a lower bound at every site, with
the root in the other part two units higher. -/
private theorem height_of_recurrence (s : Terminal n m) (q : Site n m → ℤ) (atRoot : q (natural s) = 0)
    (step : ∀ y, 2 * (midIndicator (meet y (natural s)) : ℤ) + q (join y (natural s)) ≤ 2*q y) :
    ∀ y, height s y ≤ q y := by
  have roots (t : Terminal n m) : height s (natural t) ≤ q (natural t) := by
    have z := step (natural t)
    cases s <;> cases t <;> simp only [natural, join, meet, height] at * <;>
      (try split_ifs at z) <;> simp only [midIndicator] at z <;> omega
  intro y
  cases y with
  | center => have z := step .center; simpa [meet, join, midIndicator, atRoot] using z
  | left i => exact roots (.inl i)
  | right j => exact roots (.inr j)
  | midpoint i j =>
    have z := step (.midpoint i j)
    have l := roots (.inl i)
    have r := roots (.inr j)
    cases s with
    | inl a =>
      simp only [natural,height,meet,join] at z l r atRoot ⊢
      by_cases eq : i = a
      · subst i; simp [midIndicator, atRoot] at z; omega
      · rw [if_neg (Ne.symm eq), if_neg eq] at z; simp only [midIndicator] at z; omega
    | inr b =>
      simp only [natural,height,meet,join] at z l r atRoot ⊢
      by_cases eq : j = b
      · subst j; simp [midIndicator, atRoot] at z; omega
      · rw [if_neg (Ne.symm eq), if_neg eq] at z; simp only [midIndicator] at z; omega

private theorem height_separates (s b : Terminal n m) (cross : dist s b = 1) (y : Site n m) :
    2 ≤ height s y + (siteDist (natural b) y : ℤ) := by
  cases s <;> cases b <;> simp only [dist] at cross <;> cases y <;>
    simp only [natural,height,siteDist,leftPrice,rightPrice] <;>
    (try split_ifs at *) <;> omega

theorem bound (F : Row n m → ℤ) (s t b : Terminal n m)
    (far : dist t s = 2) (cross : dist s b = 1)
    (uncross : ∀ U V : Row n m,
      2 * F (ExteriorPrice.SingleArm.pairRows meet U V) +
      F (ExteriorPrice.SingleArm.pairRows join U V) +
      F (ExteriorPrice.SingleArm.pairRows join V U) ≤ 2 * (F U + F V))
    (parity : ∀ U : Row n m, F U % 2 = ExteriorPrice.SingleArm.rowParity U % 2)
    (corner : ∀ U : Row n m, -((siteDist (natural t) (U 0) : ℤ) + siteDist (natural t) (U 1))
      ≤ 2 * F U)
    (h₁ : F ![natural t,natural s,natural s] = -2)
    (h₂ : F ![natural s,natural t,natural s] = -2)
    (x y : Site n m) :
    0 ≤ F ![natural s,x,y] + siteDist (natural b) x + siteDist (natural b) y := by
  have mt := meet_join_roots t s far
  have sub := uncross ![natural t,natural s,natural s] ![natural s,natural t,natural s]
  simp only [unroll, mt.1, mt.2, meet_self, join_root, h₁, h₂] at sub
  have cor (z : Site n m) := corner ![.center,.center,z]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, root_rad] at cor
  have tight : F ![.center,.center,natural s] = -2 := by have := cor (natural s); omega
  let P := F ![natural s,x,natural s]
  let q (z : Site n m) := F ![natural s,x,z] - P
  have bottom (z : Site n m) : -2 + (midIndicator z : ℤ) ≤ F ![.center,.center,z] := by
    have par := parity ![.center,.center,z]
    change F ![.center,.center,z] % 2 = (0 + 0 + (midIndicator z : ℤ)) % 2 at par
    have lo := cor z
    change -((2:ℤ) + 2) ≤ 2 * F ![.center,.center,z] at lo
    cases z <;> simp only [midIndicator] at par ⊢ <;> omega
  have attained := height_of_recurrence s q (by simp [q,P]) (by
    intro z
    have sc := uncross ![natural s,x,z] ![.center,.center,natural s]
    simp only [unroll,meet_center,join_center, center_join, join_root, tight] at sc
    exact (by dsimp only [q,P]; linarith [bottom (meet z (natural s))]))
  have hb := height_separates s b cross y
  have base := corner ![natural s,x,natural s]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,natural_distance,far] at base
  have opposite : dist t b = 1 := by
    cases t <;> cases s <;> cases b <;> simp_all [dist] <;> split_ifs at * <;> omega
  have tri := siteDist_triangle (natural t) (natural b) x
  rw [natural_distance,opposite] at tri
  have distParity (r : Terminal n m) (w : Site n m) :
      (siteDist (natural r) w : ℤ) % 2 = midIndicator w % 2 := by
    cases r <;> cases w <;> simp [natural,siteDist,leftPrice,rightPrice,midIndicator] <;>
      split <;> decide
  have par := parity ![natural s,x,natural s]
  have mid : midIndicator (natural s) = 0 := by cases s <;> rfl
  simp [ExteriorPrice.SingleArm.rowParity,mid] at par
  have hp := distParity b x
  have hy := attained y
  dsimp only [q,P] at hy
  omega

/-- Immediate use with the physical exterior price on an actual normalized
input. The explicit corner is the only additional lower-bound ingredient. -/
theorem bound_at_site {B : CenterProgress.Input n m} {v} {D : FourFork B.G B.c v}
    {s t b : Terminal n m} (S : CenterProgress.SingleArm D t)
    (far : dist t s = 2) (cross : dist s b = 1)
    (corner : ∀ U : Row n m, -((siteDist (natural t) (U 0) : ℤ) + siteDist (natural t) (U 1))
      ≤ 2 * S.price U)
    (h₁ : S.price ![natural t,natural s,natural s] = -2)
    (h₂ : S.price ![natural s,natural t,natural s] = -2) (x y : Site n m) :
    0 ≤ S.price ![natural s,x,y] + siteDist (natural b) x + siteDist (natural b) y :=
  bound S.price s t b far cross S.uncross S.price_parity corner h₁ h₂ x y

end Karzanov.DoubleClique.Island.CenterProgress.Receiver
