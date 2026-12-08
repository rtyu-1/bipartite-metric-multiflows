import Multiflow.Model.Duality.DoubleCliqueFreeDuality
import Multiflow.Existence.Splitting.SplitLossBound

/-! The three complete splits of four physical ports with unrestricted
terminal labels. Only the numerical four-port matching inequality is shared
with the six-terminal special case. The distances here are full siteDist units. -/
namespace Multiflow.DoubleClique.Island.SplitMetric
open Multiflow.SplitLoss (Amount Tests Nonnegative Fits value weighted_four_ports)
open private finiteSite from Multiflow.Model.Duality.DoubleCliqueFreeDuality
variable {n m : ℕ}
noncomputable instance siteType : Fintype (Site n m) := by
  letI := finiteSite (n := n) (m := m)
  exact Fintype.ofFinite _
local instance hasSite : Nonempty (Site n m) := ⟨.center⟩

noncomputable def d (x y : Site n m) : ℝ := siteDist x y

private theorem d_le (x y : Site n m) : d x y ≤ 4 := by
  have h : siteDist x y ≤ 4 := by
    cases x <;> cases y <;> simp [siteDist,leftPrice,rightPrice] <;> split_ifs <;> decide
  unfold d
  exact_mod_cast h

private theorem d_symm (x y : Site n m) : d x y = d y x := by
  unfold d
  exact_mod_cast siteDist_symm x y

private theorem d_triangle (x y z : Site n m) : d x z ≤ d x y + d y z := by
  unfold d
  exact_mod_cast siteDist_triangle x y z

private theorem d_nonneg (x y : Site n m) : 0 ≤ d x y := Nat.cast_nonneg _

/-- Total terminal reward of the two alternative pairings dominates that
of the original pairing of two disjoint unit turns. -/
theorem double_rejoin (a b c e : Site n m) :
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
theorem six_cycle (a b c e f g : Site n m) :
    2*(d a b + d c e + d f g) ≤ 3*(d a c+d c f+d f b+d b e+d e g+d g a) := by
  have arc (x y z w : Site n m) : d x w ≤ d x y+d y z+d z w := by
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

abbrev Labels (n m : ℕ) := Fin 4 → Site n m

/-- Six terminal pairs on six labelled turns, listed as 01,23,02,13,03,12. -/
structure Ends (n m : ℕ) where
  a : Site n m × Site n m
  A : Site n m × Site n m
  b : Site n m × Site n m
  B : Site n m × Site n m
  c : Site n m × Site n m
  C : Site n m × Site n m

/-- Payment by the two real terminal arms in one exterior map. -/
noncomputable def arms (f : Labels n m) (i j : Fin 4) (p : Site n m × Site n m) :=
  d p.1 (f i) + d p.2 (f j)

private theorem splice (f : Labels n m) (i j : Fin 4) (x y : Site n m) :
    d x y ≤ d x (f i) + d y (f j) + d (f i) (f j) := by
  have h := d_triangle x (f i) y
  have h' := d_triangle (f i) (f j) y
  rw [d_symm (f j) y] at h'
  linarith

private theorem same_port (f : Labels n m) (i : Fin 4) (x y : Site n m) :
    d x y ≤ d x (f i) + d y (f i) := by simpa only [d_symm (f i) y] using d_triangle x (f i) y

/-- The three deficits below are measured on one and the same terminal
pair, using the two arm prices of each child map. -/
noncomputable def deficit (f g h : Labels n m) (i j : Fin 4) (p : Site n m × Site n m) :=
  3*d p.1 p.2 - arms f i j p - arms g i j p - arms h i j p

noncomputable def limit (f g h : Labels n m) :=
  8+d (f 0) (f 1)+d (f 2) (f 3)+d (g 0) (g 2)+d (g 1) (g 3)+d (h 0) (h 3)+d (h 1) (h 2)

noncomputable def coefficients (f g h : Labels n m) (t : Ends n m) : Amount :=
  ⟨deficit f g h 0 1 t.a, deficit f g h 2 3 t.A,
   deficit f g h 0 2 t.b, deficit f g h 1 3 t.B,
   deficit f g h 0 3 t.c, deficit f g h 1 2 t.C⟩

private theorem single_template (f g h : Labels n m) (i j : Fin 4) (p : Site n m × Site n m) :
    deficit f g h i j p ≤ 8 + d (f i) (f j) := by
  unfold deficit arms
  linarith only [splice f i j p.1 p.2,d_le p.1 p.2,
    d_nonneg p.1 (g i),d_nonneg p.2 (g j),d_nonneg p.1 (h i),d_nonneg p.2 (h j)]

private theorem double_template (f g h : Labels n m) (i j k l : Fin 4)
    (p q : Site n m × Site n m) :
    deficit f g h i j p + deficit f g h k l q ≤
    8+d (f i) (f j)+d (f k) (f l)+d (g i) (g k)+d (g j) (g l)+d (h i) (h l)+d (h j) (h k) := by
  unfold deficit arms
  linarith only [double_rejoin p.1 p.2 q.1 q.2,d_le p.1 p.2,d_le q.1 q.2,
    splice f i j p.1 p.2,splice f k l q.1 q.2,splice g i k p.1 q.1,
    splice g j l p.2 q.2,splice h i l p.1 q.2,splice h j k p.2 q.1]

private theorem triangle_template (f g h : Labels n m) (i j k l : Fin 4)
    (p q r : Site n m × Site n m) :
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
theorem tests_of_potentials (f g h : Labels n m) (t : Ends n m) : Tests (coefficients f g h t) (limit f g h) := by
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
theorem turn_price_bound (f g h : Labels n m) (t : Ends n m) (x : Amount) (u : ℝ)
    (hn : Nonnegative x) (fit : Fits x u) :
    Multiflow.SplitLoss.value x (coefficients f g h t) ≤ u * limit f g h :=
  weighted_four_ports _ _ _ _ hn fit (tests_of_potentials f g h t)

/-- One port pair can carry arbitrary mixtures of terminal labels. These
entries can be sums over actual path identities with the given endpoints. -/
abbrev Mix (n m : ℕ) := Site n m × Site n m → ℝ

structure ColoredStock (n m : ℕ) where
  a : Mix n m
  A : Mix n m
  b : Mix n m
  B : Mix n m
  c : Mix n m
  C : Mix n m

noncomputable def total (z : Mix n m) : ℝ := ∑ p, z p
noncomputable def totals (z : ColoredStock n m) : Amount :=
  ⟨total z.a,total z.A,total z.b,total z.B,total z.c,total z.C⟩

def Positive (z : ColoredStock n m) : Prop := ∀ p,
  0 ≤ z.a p ∧ 0 ≤ z.A p ∧ 0 ≤ z.b p ∧ 0 ≤ z.B p ∧ 0 ≤ z.c p ∧ 0 ≤ z.C p

noncomputable def weighted (z : Mix n m) (K : Site n m × Site n m → ℝ) : ℝ := ∑ p, z p * K p

noncomputable def exteriorDeficit (f g h : Labels n m) (z : ColoredStock n m) :=
  weighted z.a (deficit f g h 0 1) + weighted z.A (deficit f g h 2 3) +
  weighted z.b (deficit f g h 0 2) + weighted z.B (deficit f g h 1 3) +
  weighted z.c (deficit f g h 0 3) + weighted z.C (deficit f g h 1 2)

private theorem max_weight (z : Mix n m) (K : Site n m × Site n m → ℝ) (hp : ∀ p, 0 ≤ z p) :
    ∃ p, weighted z K ≤ total z * K p := by
  obtain ⟨p,_,hm⟩ := Finset.exists_max_image Finset.univ K Finset.univ_nonempty
  refine ⟨p, ?_⟩
  unfold total weighted
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hm x hx) (hp x))

/-- The full four-port inequality for arbitrarily many distinct positive
path transitions, with no restriction on their denominators. -/
theorem colored_bound (f g h : Labels n m) (z : ColoredStock n m) (u : ℝ)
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
  have nn (x : Mix n m) (hx : ∀ p, 0 ≤ x p) : 0 ≤ total x := Finset.sum_nonneg (fun p _ => hx p)
  have values := turn_price_bound f g h ⟨a,A,b,B,c,C⟩ (totals z) u
    ⟨nn _ p₁,nn _ p₂,nn _ p₃,nn _ p₄,nn _ p₅,nn _ p₆⟩ fit
  dsimp only [Multiflow.SplitLoss.value,totals,coefficients] at values
  unfold exteriorDeficit
  linarith only [values,ha,hA,hb,hB,hc,hC]

/-- A split witness has full shortcuts plus its exterior arm prices.
The exterior comparison holds path by path; bypassing paths contribute
the same original reward to each of the three comparisons. -/
theorem three_split_loss (f g h : Labels n m) (z : ColoredStock n m) (u θ θ₁ θ₂ θ₃ : ℝ)
    (pos : Positive z) (fit : Fits (totals z) u)
    (outside : 4*(3*θ - (θ₁+θ₂+θ₃)) ≤ exteriorDeficit f g h z - u*(limit f g h-8)) :
    (θ-θ₁) + (θ-θ₂) + (θ-θ₃) ≤ 2*u := by
  have hl :=  colored_bound f g h z u pos fit
  linarith only [outside,hl]

end Multiflow.DoubleClique.Island.SplitMetric
