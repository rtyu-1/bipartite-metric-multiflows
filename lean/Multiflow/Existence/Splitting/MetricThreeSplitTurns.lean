import Multiflow.Existence.Splitting.SplitLossBound

/-! The fractional matching at four ports for an arbitrary real terminal
metric of diameter at most one. -/
namespace Multiflow.MetricThreeSplit
open Multiflow.SplitLoss (Amount Tests Nonnegative Fits weighted_four_ports)
noncomputable section

structure Reward (T : Type*) where
  pay : T → T → ℝ
  self : ∀ a, pay a a = 0
  symm : ∀ a b, pay a b = pay b a
  triangle : ∀ a b c, pay a c ≤ pay a b + pay b c
  bounded : ∀ a b, pay a b ≤ 1

variable {T : Type*}

/-- Total terminal reward of the two alternative pairings dominates that
of the original pairing of two disjoint unit turns. -/
theorem double_rejoin (R : Reward T) (a b c e : T) :
    R.pay a b + R.pay c e ≤ (R.pay a c + R.pay b e) + (R.pay a e + R.pay b c) := by
  have ab := R.triangle a c b
  have ab' := R.triangle a e b
  have ce := R.triangle c a e
  have ce' := R.triangle c b e
  rw [R.symm c b] at ab ce'
  rw [R.symm e b] at ab'
  rw [R.symm c a] at ce
  linarith

/-- The three opposite distances in a six-cycle are each bounded by both
three-edge arcs between their endpoints. -/
theorem six_cycle (R : Reward T) (a b c e f g : T) :
    2*(R.pay a b + R.pay c e + R.pay f g) ≤ 3*(R.pay a c+R.pay c f+R.pay f b+R.pay b e+R.pay e g+R.pay g a) := by
  have arc (x y z w : T) : R.pay x w ≤ R.pay x y+R.pay y z+R.pay z w := by
    linarith only [R.triangle x z w,R.triangle x y z]
  have h₁ := arc a c f b
  have h₂ := arc b e g a
  have h₃ := arc c f b e
  have h₄ := arc e g a c
  have h₅ := arc f b e g
  have h₆ := arc g a c f
  rw [R.symm b a] at h₂
  rw [R.symm e c] at h₄
  rw [R.symm g f] at h₆
  linarith

/-- Distances from a port to a terminal in one split graph, together with
the distance charged between the two ports. Only the two actual shortcut
lengths of this child contribute to the final inequality. -/
structure ArmPrices {T : Type*} (R : Reward T) where
  arm : Fin 4 → T → ℝ
  link : Fin 4 → Fin 4 → ℝ
  nonneg : ∀ i t, 0 ≤ arm i t
  linkNonneg : ∀ i j, 0 ≤ link i j
  symm : ∀ i j, link i j = link j i
  same : ∀ i x y, R.pay x y ≤ arm i x + arm i y
  via : ∀ i j x y, R.pay x y ≤ arm i x + arm j y + link i j

variable {R : Reward T}

/-- Six terminal pairs on six labelled turns, listed as 01,23,02,13,03,12. -/
structure Ends (T : Type*) where
  a : T × T
  A : T × T
  b : T × T
  B : T × T
  c : T × T
  C : T × T

/-- Payment by the two real terminal arms in one exterior map. -/
noncomputable def arms (f : ArmPrices R) (i j : Fin 4) (p : T × T) :=
  f.arm i p.1 + f.arm j p.2

private theorem splice (f : ArmPrices R) (i j : Fin 4) (x y : T) :
    R.pay x y ≤ f.arm i x + f.arm j y + f.link i j := f.via i j x y

private theorem same_port (f : ArmPrices R) (i : Fin 4) (x y : T) :
    R.pay x y ≤ f.arm i x + f.arm i y := f.same i x y

/-- The three deficits below are measured on one and the same terminal
pair, using the two arm prices of each child map. -/
noncomputable def deficit (f g h : ArmPrices R) (i j : Fin 4) (p : T × T) :=
  3*R.pay p.1 p.2 - arms f i j p - arms g i j p - arms h i j p

noncomputable def limit (f g h : ArmPrices R) :=
  2+f.link 0 1+f.link 2 3+g.link 0 2+g.link 1 3+h.link 0 3+h.link 1 2

noncomputable def coefficients (f g h : ArmPrices R) (t : Ends T) : Amount :=
  ⟨deficit f g h 0 1 t.a, deficit f g h 2 3 t.A,
   deficit f g h 0 2 t.b, deficit f g h 1 3 t.B,
   deficit f g h 0 3 t.c, deficit f g h 1 2 t.C⟩

private theorem single_template (f g h : ArmPrices R) (i j : Fin 4) (p : T × T) :
    deficit f g h i j p ≤ 2 + f.link i j := by
  unfold deficit arms
  linarith only [splice f i j p.1 p.2,R.bounded p.1 p.2,
    g.nonneg i p.1,g.nonneg j p.2,h.nonneg i p.1,h.nonneg j p.2]

private theorem double_template (f g h : ArmPrices R) (i j k l : Fin 4)
    (p q : T × T) :
    deficit f g h i j p + deficit f g h k l q ≤
    2+f.link i j+f.link k l+g.link i k+g.link j l+h.link i l+h.link j k := by
  unfold deficit arms
  linarith only [double_rejoin R p.1 p.2 q.1 q.2,R.bounded p.1 p.2,R.bounded q.1 q.2,
    splice f i j p.1 p.2,splice f k l q.1 q.2,splice g i k p.1 q.1,
    splice g j l p.2 q.2,splice h i l p.1 q.2,splice h j k p.2 q.1]

private theorem triangle_template (f g h : ArmPrices R) (i j k l : Fin 4)
    (p q r : T × T) :
    deficit f g h i j p + deficit f g h i k q + deficit f g h j k r ≤
    2*(2+f.link i j+f.link k l+g.link i k+g.link j l+h.link i l+h.link j k) := by
  have cy := six_cycle R p.1 p.2 q.1 q.2 r.1 r.2
  rw [R.symm r.1 p.2,R.symm r.2 p.1] at cy
  have b₁ := splice f i j p.1 p.2
  have b₂ := splice f i j q.1 r.1
  have b₃ := same_port f k q.2 r.2
  have g₁ := splice g i k q.1 q.2
  have g₂ := splice g i k p.1 r.2
  have g₃ := same_port g j p.2 r.1
  have h₁ := splice h j k r.1 r.2
  have h₂ := splice h j k p.2 q.2
  have h₃ := same_port h i p.1 q.1
  unfold deficit arms
  linarith only [cy,b₁,b₂,b₃,g₁,g₂,g₃,h₁,h₂,h₃,R.bounded p.1 p.2,R.bounded q.1 q.2,R.bounded r.1 r.2,
    f.linkNonneg k l,g.linkNonneg j l,h.linkNonneg i l]

/-- All four-port matching tests hold for arbitrary pin assignments of the
three actual child potentials. `t` may choose a different terminal pair on
every turn, including repeated terminal labels. -/
theorem tests_of_potentials (f g h : ArmPrices R) (t : Ends T) : Tests (coefficients f g h t) (limit f g h) := by
  have p₁ := f.linkNonneg 0 1
  have p₂ := f.linkNonneg 2 3
  have p₃ := g.linkNonneg 0 2
  have p₄ := g.linkNonneg 1 3
  have p₅ := h.linkNonneg 0 3
  have p₆ := h.linkNonneg 1 2
  constructor
  · unfold limit; linarith
  · have s₁ := single_template f g h 0 1 t.a
    have s₂ := single_template f g h 2 3 t.A
    have s₃ := single_template g f h 0 2 t.b
    have s₄ := single_template g f h 1 3 t.B
    have s₅ := single_template h f g 0 3 t.c
    have s₆ := single_template h f g 1 2 t.C
    simp only [coefficients,deficit,limit] at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · have v₁ := double_template f g h 0 1 2 3 t.a t.A
    have v₂ := double_template g f h 0 2 1 3 t.b t.B
    have v₃ := double_template h f g 0 3 1 2 t.c t.C
    simp only [coefficients,deficit,limit,ArmPrices.symm] at *
    exact ⟨by linarith only [v₁],by linarith only [v₂],by linarith only [v₃]⟩
  · have v₁ := triangle_template h g f 1 2 3 0 t.C t.B t.A
    have v₂ := triangle_template g h f 0 2 3 1 t.b t.c t.A
    have v₃ := triangle_template f h g 0 1 3 2 t.a t.c t.B
    have v₄ := triangle_template f g h 0 1 2 3 t.a t.b t.C
    simp only [coefficients,deficit,limit,ArmPrices.symm] at *
    exact ⟨by linarith only [v₁],by linarith only [v₂],by linarith only [v₃],by linarith only [v₄]⟩

/-- The dual bound for arbitrary nonnegative real amounts on the six turns
of four equal-capacity arms. The outside costs come from the three child
metrics; the budget also pays for their six actual shortcuts. -/
theorem turn_price_bound (f g h : ArmPrices R) (t : Ends T) (x : Amount) (u : ℝ)
    (hn : Nonnegative x) (fit : Fits x u) :
    Multiflow.SplitLoss.value x (coefficients f g h t) ≤ u * limit f g h :=
  weighted_four_ports _ _ _ _ hn fit (tests_of_potentials f g h t)

end
end Multiflow.MetricThreeSplit
