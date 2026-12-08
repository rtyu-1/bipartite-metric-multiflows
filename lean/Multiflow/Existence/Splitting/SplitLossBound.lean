import Multiflow.Model.Duality.GammaInput
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matching the four incident edges at a split vertex. Opposite pairs of
turns are (01,23), (02,13), (03,12). Edge coefficients may be negative. -/
namespace Multiflow.SplitLoss

private theorem three_singles (x y z a b c cap R : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R)
    (sum : x+y+z ≤ cap) : x*a+y*b+z*c ≤ cap*R := by
  nlinarith only [mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb hy,
    mul_le_mul_of_nonneg_left hc hz, mul_le_mul_of_nonneg_right sum hR]

/-- Subtract the fractional triangle with half-edge weight x+y+z−cap
whenever the single-edge layers do not already fit inside the budget. -/
private theorem half_triangle (x y z a b c cap R : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R)
    (sxy : x+y ≤ cap) (sxz : x+z ≤ cap) (syz : y+z ≤ cap)
    (sum : a+b+c ≤ 2*R) : x*a+y*b+z*c ≤ cap*R := by
  by_cases enough : x+y+z ≤ cap
  · exact three_singles _ _ _ _ _ _ _ _ hx hy hz hR ha hb hc enough
  · let t := x+y+z-cap
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hxa : 0 ≤ x-t := by dsimp [t]; linarith
    have hyb : 0 ≤ y-t := by dsimp [t]; linarith
    have hzc : 0 ≤ z-t := by dsimp [t]; linarith
    have h₁ := mul_le_mul_of_nonneg_left ha hxa
    have h₂ := mul_le_mul_of_nonneg_left hb hyb
    have h₃ := mul_le_mul_of_nonneg_left hc hzc
    have h₄ := mul_le_mul_of_nonneg_left sum ht
    dsimp [t] at h₁ h₂ h₃ h₄
    nlinarith only [h₁,h₂,h₃,h₄]

structure Amount where
  a : ℝ
  A : ℝ
  b : ℝ
  B : ℝ
  c : ℝ
  C : ℝ

def Nonnegative (x : Amount) : Prop :=
  0 ≤ x.a ∧ 0 ≤ x.A ∧ 0 ≤ x.b ∧ 0 ≤ x.B ∧ 0 ≤ x.c ∧ 0 ≤ x.C

/-- The four individual physical arm budgets, with no odd-set inequality. -/
def Fits (x : Amount) (u : ℝ) : Prop :=
  x.a + x.b + x.c ≤ u ∧ x.a + x.B + x.C ≤ u ∧
  x.A + x.b + x.C ≤ u ∧ x.A + x.B + x.c ≤ u

/-- Bounds on an empty stock, six singles, three disjoint double turns and
four half-triangles. They suffice for all fractional transition stocks. -/
structure Tests (c : Amount) (R : ℝ) : Prop where
  empty : 0 ≤ R
  singles : c.a ≤ R ∧ c.A ≤ R ∧ c.b ≤ R ∧ c.B ≤ R ∧ c.c ≤ R ∧ c.C ≤ R
  doubles : c.a+c.A ≤ R ∧ c.b+c.B ≤ R ∧ c.c+c.C ≤ R
  triangles : c.A+c.B+c.C ≤ 2*R ∧ c.A+c.b+c.c ≤ 2*R ∧
    c.a+c.B+c.c ≤ 2*R ∧ c.a+c.b+c.C ≤ 2*R

noncomputable def value (x c : Amount) : ℝ :=
  x.a*c.a+x.A*c.A+x.b*c.b+x.B*c.B+x.c*c.c+x.C*c.C

private theorem residual (x c : Amount) (u R : ℝ) (hn : Nonnegative x) (fit : Fits x u)
    (test : Tests c R) (za : x.a = 0 ∨ x.A = 0) (zb : x.b = 0 ∨ x.B = 0)
    (zc : x.c = 0 ∨ x.C = 0) : value x c ≤ u*R := by
  obtain ⟨a,A,b,B,c',C⟩ := x
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hn
  obtain ⟨v₀,v₁,v₂,v₃⟩ := fit
  obtain ⟨emp,⟨s₁,s₂,s₃,s₄,s₅,s₆⟩,_,⟨t₁,t₂,t₃,t₄⟩⟩ := test
  dsimp only at *
  unfold value
  dsimp only
  rcases za with rfl|rfl <;> rcases zb with rfl|rfl <;> rcases zc with rfl|rfl <;>
    simp only [zero_add,add_zero,zero_mul] at * <;>
    first
    | apply three_singles <;> assumption
    | apply half_triangle <;> assumption

/-- A direct decomposition proof of the four-port fractional matching bound.
Removing opposite-pair minima spends the same amount at all four ports.
The remaining positive turns lie on one star or one triangle. -/
theorem weighted_four_ports (x c : Amount) (u R : ℝ)
    (hn : Nonnegative x) (fit : Fits x u) (test : Tests c R) : value x c ≤ u*R := by
  let a := min x.a x.A
  let b := min x.b x.B
  let d := min x.c x.C
  let y : Amount := ⟨x.a-a,x.A-a,x.b-b,x.B-b,x.c-d,x.C-d⟩
  have hminA := And.intro (min_le_left x.a x.A) (min_le_right x.a x.A)
  have hminB := And.intro (min_le_left x.b x.B) (min_le_right x.b x.B)
  have hminC := And.intro (min_le_left x.c x.C) (min_le_right x.c x.C)
  have hny : Nonnegative y := by
    dsimp [Nonnegative,y,a,b,d]; exact ⟨sub_nonneg.2 hminA.1,sub_nonneg.2 hminA.2,
      sub_nonneg.2 hminB.1,sub_nonneg.2 hminB.2,sub_nonneg.2 hminC.1,sub_nonneg.2 hminC.2⟩
  have fitY : Fits y (u-a-b-d) := by
    obtain ⟨p,q,r,s⟩ := fit
    dsimp [Fits,y]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have one (r s : ℝ) : r-min r s = 0 ∨ s-min r s = 0 := by
    rcases le_total r s with h|h <;> simp [min_eq_left, min_eq_right, h]
  have rr := residual y c _ _ hny fitY test (one x.a x.A) (one x.b x.B) (one x.c x.C)
  obtain ⟨p,q,r,s,t,w⟩ := hn
  have pa := mul_le_mul_of_nonneg_left test.doubles.1 (le_min p q)
  have pb := mul_le_mul_of_nonneg_left test.doubles.2.1 (le_min r s)
  have pc := mul_le_mul_of_nonneg_left test.doubles.2.2 (le_min t w)
  unfold value at rr ⊢
  dsimp [y,a,b,d] at rr
  nlinarith only [rr,pa,pb,pc]

/-- Γ prices use four times the normalized terminal reward. -/
noncomputable def d (x y : Gamma.Label) : ℝ := Gamma.dist x y

private theorem d_le (x y : Gamma.Label) : d x y ≤ 4 := by
  have tab : ∀ u v : Gamma.Label, Gamma.dist u v ≤ 4 := by decide +kernel
  unfold d
  exact_mod_cast tab x y

private theorem d_symm (x y : Gamma.Label) : d x y = d y x := by
  unfold d
  exact_mod_cast Gamma.dist_symm x y

private theorem d_triangle (x y z : Gamma.Label) : d x z ≤ d x y + d y z := by
  unfold d
  exact_mod_cast Gamma.dist_triangle x y z

private theorem d_nonneg (x y : Gamma.Label) : 0 ≤ d x y := Nat.cast_nonneg _

/-- Total terminal reward of the two alternative pairings dominates that
of the original pairing of two disjoint unit turns. -/
theorem double_rejoin (a b c e : Gamma.Label) :
    d a b + d c e ≤ (d a c + d b e) + (d a e + d b c) := by
  have ab := d_triangle a c b
  have ab' := d_triangle a e b
  have ce := d_triangle c a e
  have ce' := d_triangle c b e
  rw [d_symm c b] at ab ce'
  rw [d_symm e b] at ab'
  rw [d_symm c a] at ce
  linarith

/-- The three opposite distances in a six-cycle are each bounded by both
three-edge arcs between their endpoints. -/
theorem six_cycle (a b c e f g : Gamma.Label) :
    2*(d a b + d c e + d f g) ≤ 3*(d a c+d c f+d f b+d b e+d e g+d g a) := by
  have arc (x y z w : Gamma.Label) : d x w ≤ d x y+d y z+d z w := by
    linarith only [d_triangle x z w,d_triangle x y z]
  have h₁ := arc a c f b
  have h₂ := arc b e g a
  have h₃ := arc c f b e
  have h₄ := arc e g a c
  have h₅ := arc f b e g
  have h₆ := arc g a c f
  rw [d_symm b a] at h₂
  rw [d_symm e c] at h₄
  rw [d_symm g f] at h₆
  linarith

/-- A single turn has one surviving split and loses at most two units of
normalized terminal reward in the other two combined. -/
theorem single_loss (a b : Gamma.Label) (r₁ r₂ r₃ : ℝ) (retain : d a b ≤ r₁)
    (nn₂ : 0 ≤ r₂) (nn₃ : 0 ≤ r₃) : 3*d a b-(r₁+r₂+r₃) ≤ 8 := by
  linarith only [retain,nn₂,nn₃,d_le a b]

/-- Each of the three complete splits realizes its own routing of the four
actual arms. Their combined loss is at most two normalized reward units. -/
theorem double_loss (a b c e : Gamma.Label) (r₁ r₂ r₃ : ℝ)
    (retain : d a b+d c e ≤ r₁) (alt₁ : d a c+d b e ≤ r₂) (alt₂ : d a e+d b c ≤ r₃) :
    3*(d a b + d c e) - (r₁+r₂+r₃) ≤ 8 := by
  linarith only [double_rejoin a b c e,retain,alt₁,alt₂,d_le a b,d_le c e]

/-- The third pair in each new routing joins two arms at the same port.
Each listed pair has weight 1/2, so the bound is at the original scale. -/
theorem triangle_loss (a b c e f g : Gamma.Label) (r₁ r₂ r₃ : ℝ)
    (one : (d a b+d c f+d e g)/2 ≤ r₁)
    (two : (d c e+d a g+d b f)/2 ≤ r₂)
    (three : (d f g+d b e+d a c)/2 ≤ r₃) :
    3*(d a b+d c e+d f g)/2-(r₁+r₂+r₃) ≤ 8 := by
  have hs := six_cycle a b c e f g
  rw [d_symm f b,d_symm g a] at hs
  linarith only [hs,one,two,three,d_le a b,d_le c e,d_le f g]

abbrev Labels := Fin 4 → Gamma.Label

/-- Six terminal pairs on six labelled turns, listed as 01,23,02,13,03,12. -/
structure Ends where
  a : Gamma.Label × Gamma.Label
  A : Gamma.Label × Gamma.Label
  b : Gamma.Label × Gamma.Label
  B : Gamma.Label × Gamma.Label
  c : Gamma.Label × Gamma.Label
  C : Gamma.Label × Gamma.Label

/-- Payment by the two real terminal arms in one exterior map. -/
noncomputable def arms (f : Labels) (i j : Fin 4) (p : Gamma.Label × Gamma.Label) :=
  d p.1 (f i) + d p.2 (f j)

private theorem splice (f : Labels) (i j : Fin 4) (x y : Gamma.Label) :
    d x y ≤ d x (f i) + d y (f j) + d (f i) (f j) := by
  have h := d_triangle x (f i) y
  have h' := d_triangle (f i) (f j) y
  rw [d_symm (f j) y] at h'
  linarith

private theorem same_port (f : Labels) (i : Fin 4) (x y : Gamma.Label) :
    d x y ≤ d x (f i) + d y (f i) := by simpa only [d_symm (f i) y] using d_triangle x (f i) y

/-- The three deficits below are measured on one and the same terminal
pair, using the two arm prices of each child map. -/
noncomputable def deficit (f g h : Labels) (i j : Fin 4) (p : Gamma.Label × Gamma.Label) :=
  3*d p.1 p.2 - arms f i j p - arms g i j p - arms h i j p

noncomputable def limit (f g h : Labels) :=
  8+d (f 0) (f 1)+d (f 2) (f 3)+d (g 0) (g 2)+d (g 1) (g 3)+d (h 0) (h 3)+d (h 1) (h 2)

noncomputable def coefficients (f g h : Labels) (t : Ends) : Amount :=
  ⟨deficit f g h 0 1 t.a, deficit f g h 2 3 t.A,
   deficit f g h 0 2 t.b, deficit f g h 1 3 t.B,
   deficit f g h 0 3 t.c, deficit f g h 1 2 t.C⟩

private theorem single_template (f g h : Labels) (i j : Fin 4) (p : Gamma.Label × Gamma.Label) :
    deficit f g h i j p ≤ 8 + d (f i) (f j) := by
  unfold deficit arms
  linarith only [splice f i j p.1 p.2,d_le p.1 p.2,
    d_nonneg p.1 (g i),d_nonneg p.2 (g j),d_nonneg p.1 (h i),d_nonneg p.2 (h j)]

private theorem double_template (f g h : Labels) (i j k l : Fin 4)
    (p q : Gamma.Label × Gamma.Label) :
    deficit f g h i j p + deficit f g h k l q ≤
    8+d (f i) (f j)+d (f k) (f l)+d (g i) (g k)+d (g j) (g l)+d (h i) (h l)+d (h j) (h k) := by
  unfold deficit arms
  linarith only [double_rejoin p.1 p.2 q.1 q.2,d_le p.1 p.2,d_le q.1 q.2,
    splice f i j p.1 p.2,splice f k l q.1 q.2,splice g i k p.1 q.1,
    splice g j l p.2 q.2,splice h i l p.1 q.2,splice h j k p.2 q.1]

private theorem triangle_template (f g h : Labels) (i j k l : Fin 4)
    (p q r : Gamma.Label × Gamma.Label) :
    deficit f g h i j p + deficit f g h i k q + deficit f g h j k r ≤
    2*(8+d (f i) (f j)+d (f k) (f l)+d (g i) (g k)+d (g j) (g l)+d (h i) (h l)+d (h j) (h k)) := by
  have cy := six_cycle p.1 p.2 q.1 q.2 r.1 r.2
  rw [d_symm r.1 p.2,d_symm r.2 p.1] at cy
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
  linarith only [cy,b₁,b₂,b₃,g₁,g₂,g₃,h₁,h₂,h₃,d_le p.1 p.2,d_le q.1 q.2,d_le r.1 r.2,
    d_nonneg (f k) (f l),d_nonneg (g j) (g l),d_nonneg (h i) (h l)]

/-- All four-port matching tests hold for arbitrary pin assignments of the
three actual child potentials. `t` may choose a different terminal pair on
every turn, including repeated terminal labels. -/
theorem tests_of_potentials (f g h : Labels) (t : Ends) : Tests (coefficients f g h t) (limit f g h) := by
  have p₁ := d_nonneg (f 0) (f 1)
  have p₂ := d_nonneg (f 2) (f 3)
  have p₃ := d_nonneg (g 0) (g 2)
  have p₄ := d_nonneg (g 1) (g 3)
  have p₅ := d_nonneg (h 0) (h 3)
  have p₆ := d_nonneg (h 1) (h 2)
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
    simp only [coefficients,deficit,limit,d_symm] at *
    exact ⟨by linarith only [v₁],by linarith only [v₂],by linarith only [v₃]⟩
  · have v₁ := triangle_template h g f 1 2 3 0 t.C t.B t.A
    have v₂ := triangle_template g h f 0 2 3 1 t.b t.c t.A
    have v₃ := triangle_template f h g 0 1 3 2 t.a t.c t.B
    have v₄ := triangle_template f g h 0 1 2 3 t.a t.b t.C
    simp only [coefficients,deficit,limit,d_symm] at *
    exact ⟨by linarith only [v₁],by linarith only [v₂],by linarith only [v₃],by linarith only [v₄]⟩

/-- The dual bound for arbitrary nonnegative real amounts on the six turns
of four equal-capacity arms. The outside costs come from the three child
metrics; the budget also pays for their six actual shortcuts. -/
theorem turn_price_bound (f g h : Labels) (t : Ends) (x : Amount) (u : ℝ)
    (hn : Nonnegative x) (fit : Fits x u) :
    value x (coefficients f g h t) ≤ u * limit f g h :=
  weighted_four_ports _ _ _ _ hn fit (tests_of_potentials f g h t)

/-- One port pair can carry arbitrary mixtures of terminal labels. These
entries can be sums over actual path identities with the given endpoints. -/
abbrev Mix := Gamma.Label × Gamma.Label → ℝ

structure ColoredStock where
  a : Mix
  A : Mix
  b : Mix
  B : Mix
  c : Mix
  C : Mix

noncomputable def total (z : Mix) : ℝ := ∑ p, z p
noncomputable def totals (z : ColoredStock) : Amount :=
  ⟨total z.a,total z.A,total z.b,total z.B,total z.c,total z.C⟩

def Positive (z : ColoredStock) : Prop := ∀ p,
  0 ≤ z.a p ∧ 0 ≤ z.A p ∧ 0 ≤ z.b p ∧ 0 ≤ z.B p ∧ 0 ≤ z.c p ∧ 0 ≤ z.C p

noncomputable def weighted (z : Mix) (K : Gamma.Label × Gamma.Label → ℝ) : ℝ := ∑ p, z p * K p

noncomputable def exteriorDeficit (f g h : Labels) (z : ColoredStock) :=
  weighted z.a (deficit f g h 0 1) + weighted z.A (deficit f g h 2 3) +
  weighted z.b (deficit f g h 0 2) + weighted z.B (deficit f g h 1 3) +
  weighted z.c (deficit f g h 0 3) + weighted z.C (deficit f g h 1 2)

private theorem max_weight (z : Mix) (K : Gamma.Label × Gamma.Label → ℝ) (hp : ∀ p, 0 ≤ z p) :
    ∃ p, weighted z K ≤ total z * K p := by
  obtain ⟨p,_,hm⟩ := Finset.exists_max_image Finset.univ K Finset.univ_nonempty
  refine ⟨p, ?_⟩
  unfold total weighted
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hm x hx) (hp x))

/-- The full four-port inequality for arbitrarily many distinct positive
path transitions, with no restriction on their denominators. -/
theorem colored_bound (f g h : Labels) (z : ColoredStock) (u : ℝ)
    (pos : Positive z) (fit : Fits (totals z) u) : exteriorDeficit f g h z ≤ u * limit f g h := by
  have p₁ (p) := (pos p).1
  have p₂ (p) := (pos p).2.1
  have p₃ (p) := (pos p).2.2.1
  have p₄ (p) := (pos p).2.2.2.1
  have p₅ (p) := (pos p).2.2.2.2.1
  have p₆ (p) := (pos p).2.2.2.2.2
  obtain ⟨a,ha⟩ := max_weight z.a (deficit f g h 0 1) p₁
  obtain ⟨A,hA⟩ := max_weight z.A (deficit f g h 2 3) p₂
  obtain ⟨b,hb⟩ := max_weight z.b (deficit f g h 0 2) p₃
  obtain ⟨B,hB⟩ := max_weight z.B (deficit f g h 1 3) p₄
  obtain ⟨c,hc⟩ := max_weight z.c (deficit f g h 0 3) p₅
  obtain ⟨C,hC⟩ := max_weight z.C (deficit f g h 1 2) p₆
  have nn (x : Mix) (hx : ∀ p, 0 ≤ x p) : 0 ≤ total x := Finset.sum_nonneg (fun p _ => hx p)
  have values := turn_price_bound f g h ⟨a,A,b,B,c,C⟩ (totals z) u
    ⟨nn _ p₁,nn _ p₂,nn _ p₃,nn _ p₄,nn _ p₅,nn _ p₆⟩ fit
  dsimp only [value,totals,coefficients] at values
  unfold exteriorDeficit
  linarith only [values,ha,hA,hb,hB,hc,hC]

/-- A split witness has full shortcuts plus its exterior arm prices.
The exterior comparison holds path by path; bypassing paths contribute
the same original reward to each of the three comparisons. -/
theorem three_split_loss (f g h : Labels) (z : ColoredStock) (u θ θ₁ θ₂ θ₃ : ℝ)
    (pos : Positive z) (fit : Fits (totals z) u)
    (outside : 4*(3*θ - (θ₁+θ₂+θ₃)) ≤ exteriorDeficit f g h z - u*(limit f g h-8)) :
    (θ-θ₁) + (θ-θ₂) + (θ-θ₃) ≤ 2*u := by
  have hl :=  colored_bound f g h z u pos fit
  linarith only [outside,hl]

end Multiflow.SplitLoss
