import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! Integer magnitudes in the reduced rational primitives of the pinned
Batteries implementation. Rational numerators use a separate sign. -/
namespace Multiflow.DoubleClique.RatPrimitiveBits
open InputPolynomial (numdenWidth)

/-- The last two registers are the rational result. Temporary signed
integers are recorded by their absolute values, unsigned integers directly. -/
structure Registers where
  num : ℤ
  den : ℕ
  temps : List ℕ

def Registers.Small (r : Registers) (k : ℕ) : Prop :=
  r.num.natAbs.size≤k ∧ r.den.size≤k ∧ ∀ z∈r.temps, z.size≤k

private def combine (subtract : Bool) (x y : ℤ) := if subtract then x-y else x+y

private def reduced (num : ℤ) (den g : ℕ) (temps : List ℕ) : Registers :=
  if g=1 then ⟨num,den,temps⟩ else ⟨num.tdiv g,den/g,temps⟩

def sum (subtract : Bool) (a b : ℚ) : Registers :=
  let g := a.den.gcd b.den
  if g=1 then
    let x := a.num*(b.den:ℤ)
    let y := b.num*(a.den:ℤ)
    ⟨combine subtract x y,a.den*b.den,[g,x.natAbs,y.natAbs]⟩
  else
    let ad := a.den/g
    let bd := b.den/g
    let x := a.num*(bd:ℤ)
    let y := b.num*(ad:ℤ)
    let top := combine subtract x y
    let den := ad*b.den
    let g1 := top.natAbs.gcd g
    reduced top den g1 [g,ad,bd,x.natAbs,y.natAbs,top.natAbs,den,g1]

def product (a b : ℚ) : Registers :=
  let g1 := a.num.natAbs.gcd b.den
  let g2 := b.num.natAbs.gcd a.den
  let x := a.num.tdiv g1
  let y := b.num.tdiv g2
  let u := a.den/g2
  let v := b.den/g1
  ⟨x*y,u*v,[g1,g2,x.natAbs,y.natAbs,u,v]⟩

def inverse (a : ℚ) : Registers :=
  if a.num<0 then ⟨-(a.den:ℤ),a.num.natAbs,[]⟩
  else if 0<a.num then ⟨a.den,a.num.natAbs,[]⟩ else ⟨a.num,a.den,[]⟩

def negate (a : ℚ) : Registers := ⟨-a.num,a.den,[]⟩

def less (a b : ℚ) : Bool × List ℕ :=
  if a.num<0 && 0≤b.num then (true,[])
  else if a.num=0 then (decide (0<b.num),[])
  else if 0<a.num && b.num≤0 then (false,[])
  else
    let x := a.num*(b.den:ℤ)
    let y := b.num*(a.den:ℤ)
    (decide (x<y),[x.natAbs,y.natAbs])

def Registers.Returns (r : Registers) (q : ℚ) : Prop := r.num=q.num ∧ r.den=q.den

private theorem reduced_returns (x : ℤ) (d g : ℕ) (ts : List ℕ) (nz cop) :
    (reduced x d g ts).Returns (Rat.maybeNormalize x d g nz cop) := by
  by_cases one : g=1 <;> simp [Registers.Returns,reduced,Rat.maybeNormalize,one]

/-- Definitional source check of the two addition/subtraction branches,
including both tests for a gcd of one and the truncated signed quotient. -/
theorem sum_returns (s : Bool) (a b : ℚ) :
    (sum s a b).Returns (if s then a-b else a+b) := by
  cases s
  · change (sum false a b).Returns (Rat.add a b)
    unfold sum Registers.Returns Rat.add
    by_cases h : a.den.gcd b.den=1
    · simp [h,combine]
    · simp only [if_neg h,dif_neg h]
      exact reduced_returns ..
  · change (sum true a b).Returns (Rat.sub a b)
    unfold sum Registers.Returns Rat.sub
    by_cases h : a.den.gcd b.den=1
    · simp [h,combine]
    · simp only [if_neg h,dif_neg h]
      exact reduced_returns ..

theorem product_returns (a b : ℚ) : (product a b).Returns (a*b) := by
  change (product a b).Returns (Rat.mul a b)
  unfold Rat.mul
  exact ⟨rfl,rfl⟩

theorem inverse_returns (a : ℚ) : (inverse a).Returns a.inv := by
  unfold inverse Rat.inv Registers.Returns
  split <;> rename_i h <;> simp [h]
  split <;> rename_i k <;> simp [k]

theorem negate_returns (a : ℚ) : (negate a).Returns (-a) := ⟨rfl,rfl⟩

theorem division_returns (a b : ℚ) : (product a b.inv).Returns (a/b) := product_returns a b.inv

theorem less_returns (a b : ℚ) : (less a b).1 = a.blt b := by
  by_cases h : (a.num<0 && 0≤b.num)=true
  · simp only [less,Rat.blt,if_pos h]
  · by_cases k : a.num=0
    · simp only [less,Rat.blt,if_neg h,if_pos k]
    · by_cases j : (0<a.num && b.num≤0)=true
      · simp only [less,Rat.blt,if_neg h,if_neg k,if_pos j]
      · simp only [less,Rat.blt,if_neg h,if_neg k,if_neg j]

private theorem bits_mul {x y W : ℕ} (hx : x.size≤W) (hy : y.size≤W) : (x*y).size≤2*W := by
  apply Nat.size_le.mpr
  rw [two_mul,pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.size_le.mp hx).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hy) (by positivity))

private theorem bits_combine (s : Bool) {x y : ℤ} {W : ℕ}
    (hx : x.natAbs.size≤W) (hy : y.natAbs.size≤W) : (combine s x y).natAbs.size≤W+1 := by
  have mag : (combine s x y).natAbs≤x.natAbs+y.natAbs := by
    cases s
    · exact Int.natAbs_add_le ..
    · exact Int.natAbs_sub_le ..
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp hx
  have := Nat.size_le.mp hy
  omega

private theorem bits_gcd {x y W : ℕ} (hy : 0<y) (h : y.size≤W) : (x.gcd y).size≤W :=
  (Nat.size_le_size (Nat.le_of_dvd hy (Nat.gcd_dvd_right ..))).trans h

private theorem bits_div {x W : ℕ} (g : ℕ) (h : x.size≤W) : (x/g).size≤W :=
  (Nat.size_le_size (Nat.div_le_self ..)).trans h

private theorem bits_tdiv {x : ℤ} {W : ℕ} (g : ℕ) (h : x.natAbs.size≤W) : (x.tdiv g).natAbs.size≤W :=
  (Nat.size_le_size (Int.natAbs_tdiv_le_natAbs ..)).trans h

private theorem reduced_small {x : ℤ} {d W : ℕ} (g : ℕ) {ts : List ℕ}
    (hx : x.natAbs.size≤W) (hd : d.size≤W) (hh : ∀ z∈ts,z.size≤W) :
    (reduced x d g ts).Small W := by
  unfold reduced
  split
  · exact ⟨hx,hd,hh⟩
  · exact ⟨bits_tdiv g hx,bits_div g hd,hh⟩

theorem sum_small (s : Bool) (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    (sum s a b).Small (2*W+1) := by
  obtain ⟨an,ad⟩ := max_le_iff.mp ha
  obtain ⟨bn,bd⟩ := max_le_iff.mp hb
  let g := a.den.gcd b.den
  have gg : g.size≤W := bits_gcd b.den_pos bd
  have w : W≤2*W+1 := by omega
  have u : 2*W≤2*W+1 := Nat.le_succ _
  have cross (x : ℤ) (y : ℕ) (hx : x.natAbs.size≤W) (hy : y.size≤W) :
      (x*(y:ℤ)).natAbs.size≤2*W := by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using bits_mul hx hy
  unfold sum
  dsimp only
  split
  · have ax := cross a.num b.den an bd
    have bx := cross b.num a.den bn ad
    have dx := bits_mul ad bd
    refine ⟨bits_combine s ax bx,dx.trans u,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨gg.trans w,ax.trans u,bx.trans u⟩
  · have ad' := bits_div g ad
    have bd' := bits_div g bd
    have ax := cross a.num (b.den/g) an bd'
    have bx := cross b.num (a.den/g) bn ad'
    have axbx := bits_combine s ax bx
    have dx := bits_mul ad' bd
    have gg1 := bits_gcd (x:=(combine s (a.num*↑(b.den/g)) (b.num*↑(a.den/g))).natAbs)
      (Nat.gcd_pos_of_pos_right _ b.den_pos) gg
    apply reduced_small _ axbx (dx.trans u)
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨gg.trans w,ad'.trans w,bd'.trans w,ax.trans u,bx.trans u,axbx,dx.trans u,gg1.trans w⟩

theorem product_small (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    (product a b).Small (2*W) := by
  obtain ⟨an,ad⟩ := max_le_iff.mp ha
  obtain ⟨bn,bd⟩ := max_le_iff.mp hb
  let g := a.num.natAbs.gcd b.den
  let h := b.num.natAbs.gcd a.den
  have gg : g.size≤W := bits_gcd b.den_pos bd
  have hh : h.size≤W := bits_gcd a.den_pos ad
  have ax := bits_tdiv g an
  have bx := bits_tdiv h bn
  have au := bits_div h ad
  have bu := bits_div g bd
  have w : W≤2*W := by omega
  have xy := bits_mul ax bx
  have uv := bits_mul au bu
  refine ⟨?_,uv,?_⟩
  · simpa only [product,Int.natAbs_mul] using xy
  · simp only [product,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨gg.trans w,hh.trans w,ax.trans w,bx.trans w,au.trans w,bu.trans w⟩

theorem inverse_small (a : ℚ) {W : ℕ} (ha : numdenWidth a≤W) : (inverse a).Small W := by
  obtain ⟨an,ad⟩ := max_le_iff.mp ha
  unfold inverse
  split <;> simp [Registers.Small,Int.natAbs_neg,an,ad]
  split <;> simp [Registers.Small,an,ad]

theorem negate_small (a : ℚ) {W : ℕ} (ha : numdenWidth a≤W) : (negate a).Small W := by
  obtain ⟨an,ad⟩ := max_le_iff.mp ha
  simp [negate,Registers.Small,an,ad]

theorem division_small (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    (inverse b).Small W ∧ (product a b.inv).Small (2*W) := by
  have inv := inverse_small b hb
  obtain ⟨x,y⟩ := inverse_returns b
  exact ⟨inv,product_small a b.inv ha (max_le (x ▸ inv.1) (y ▸ inv.2.1))⟩

theorem less_small (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    ∀ z∈(less a b).2,z.size≤2*W := by
  obtain ⟨an,ad⟩ := max_le_iff.mp ha
  obtain ⟨bn,bd⟩ := max_le_iff.mp hb
  by_cases h : (a.num<0 && 0≤b.num)=true
  · simp only [less,if_pos h,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  · by_cases k : a.num=0
    · simp only [less,if_neg h,if_pos k,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    · by_cases j : (0<a.num && b.num≤0)=true
      · simp only [less,if_neg h,if_neg k,if_pos j,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
      · simp only [less,if_neg h,if_neg k,if_neg j,List.forall_mem_cons,List.not_mem_nil,
          IsEmpty.forall_iff,implies_true,and_true,Int.natAbs_mul,Int.natAbs_natCast]
        exact ⟨bits_mul an bd,bits_mul bn ad⟩

/-- Every Euclidean remainder step in the source definition of Nat.gcd
preserves the maximum bit length of its two incoming arguments. -/
theorem gcd_step (x y W : ℕ) (hx : x.size≤W) (hy : y.size≤W) :
    (y%x).size≤W ∧ x.size≤W := ⟨(Nat.size_le_size (Nat.mod_le ..)).trans hy,hx⟩

/-- The recursive call in the nonzero branch of the source definition of
Nat.gcd. Its initial arguments and every reached pair remain bounded. -/
inductive GcdCall (a b : ℕ) : ℕ → ℕ → Prop where
  | start : GcdCall a b a b
  | next {x y} : GcdCall a b x y → x≠0 → GcdCall a b (y%x) x

theorem gcd_reached {a b x y W : ℕ} (h : GcdCall a b x y) (ha : a.size≤W) (hb : b.size≤W) :
    x.size≤W ∧ y.size≤W ∧ x.gcd y=a.gcd b := by
  induction h with
  | start => exact ⟨ha,hb,rfl⟩
  | @next x y _ _ ih =>
    have step := gcd_step x y W ih.1 ih.2.1
    exact ⟨step.1,step.2,(Nat.gcd_rec x y).symm.trans ih.2.2⟩

end Multiflow.DoubleClique.RatPrimitiveBits
