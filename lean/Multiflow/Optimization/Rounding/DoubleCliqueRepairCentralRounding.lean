import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
import Mathlib.Data.Nat.Size

/-! A product-Newton step leaves a strict margin in the central
neighbourhood. An affine correction may spend part of that margin on
coordinate errors in both the primal and dual vectors. -/

namespace Multiflow.AlgorithmArithmetic.InitialCentral.RepairRounding

open Finset Matrix AlgorithmArithmeticCG
open AlgorithmArithmetic.InitialBox.Projection (Columns independent)
open AlgorithmArithmeticSparse.Newton.Schedule (rate rate_spec)
open private advanceAt from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRun

variable {m r : ℕ}

def productError (z : Point m) := ∑ i : Fin m, |z.x[i.val]*z.s[i.val]-z.μ|

theorem advance_product_error (C : Columns (Fin m) r) (full : independent C)
    (z : Point m) (near : Near z) :
    productError (advance C z).value ≤ (advance C z).value.μ / 64 := by
  have h := rate_spec m
  have move := newton_centered C full (coordinates z.x) (coordinates z.s) z.μ (rate m)
    near.1 h.2.1 (by simpa only [mul_comm] using h.2.2)
    (fun i => (near.2.1 i).1) (fun i => (near.2.1 i).2) near.2.2
  simpa only [productError,advance,advanceAt,coordinates,Vector.getElem_ofFn] using move.2

private theorem central_of_error (z : Point m) (mp : 0 < z.μ)
    (error : productError z ≤ z.μ/8) :
    (∑ i : Fin m, ((z.x[i.val]*z.s[i.val]-z.μ)/z.μ)^2) ≤ 1/64 := by
  let f (i : Fin m) := (z.x[i.val]*z.s[i.val]-z.μ)/z.μ
  have total : (∑ i, |f i|) ≤ 1/8 := by
    dsimp only [f]
    simp_rw [abs_div, abs_of_pos mp, div_eq_mul_inv]
    rw [←sum_mul,←div_eq_mul_inv]
    apply (div_le_iff₀ mp).mpr
    change productError z ≤ _
    linarith
  have squares := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => |f i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at squares
  have bound := (sq_le_sq₀ (sum_nonneg (s := univ) fun j _ => abs_nonneg (f j))
    (by norm_num : (0:ℚ) ≤ 1/8)).mpr total
  change (∑ i, (f i)^2) ≤ _
  linarith

/-- Each of two coordinate perturbations is at most δ. The explicit
mesh condition pays for their first-order and mixed product errors, and
also keeps both rounded coordinates strictly positive. -/
theorem perturb_near (q w : Point m) (same : w.μ = q.μ)
    (mp : 0 < q.μ) (pos : ∀ i : Fin m, 0<q.x[i.val] ∧ 0<q.s[i.val])
    (err : productError q ≤ q.μ/64)
    (B δ : ℚ) (b0 : 0 ≤ B) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (bound : ∀ i : Fin m, |q.x[i.val]| ≤ B ∧ |q.s[i.val]| ≤ B)
    (drift : ∀ i : Fin m, |w.x[i.val]-q.x[i.val]| ≤ δ ∧ |w.s[i.val]-q.s[i.val]| ≤ δ)
    (mesh : 64*((m:ℚ)+1)*(2*B+1)*δ ≤ q.μ) : Near w := by
  let E := (2*B+1)*δ
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have dim0 : 0 ≤ (m:ℚ) := by positivity
  have scaled : 64*((m:ℚ)+1)*E ≤ q.μ := by simpa only [E,mul_assoc] using mesh
  have localE : E ≤ q.μ/64 := by nlinarith only [scaled,mul_nonneg dim0 E0]
  have totalE : (m:ℚ)*E ≤ q.μ/64 := by nlinarith only [scaled,E0]
  have dB : δ*B ≤ q.μ/64 := by
    apply le_trans _ localE
    dsimp only [E]
    nlinarith only [d0,mul_nonneg d0 b0]
  have signs (i : Fin m) : 0 < w.x[i.val] ∧ 0 < w.s[i.val] := by
    have own := (single_le_sum (f := fun j : Fin m => |q.x[j.val]*q.s[j.val]-q.μ|)
      (fun _ _ => abs_nonneg _) (mem_univ i)).trans err
    have lb := (abs_le.mp own).1
    have b := bound i
    have diff := drift i
    have x := (abs_le.mp diff.1).1
    have s := (abs_le.mp diff.2).1
    have bx := (le_abs_self (q.x[i.val])).trans b.1
    have bs := (le_abs_self (q.s[i.val])).trans b.2
    constructor
    · by_contra! nonpos
      have small : q.x[i.val] ≤ δ := by linarith
      have cmp := mul_le_mul small bs (pos i).2.le d0
      linarith
    · by_contra! nonpos
      have small : q.s[i.val] ≤ δ := by linarith
      have cmp := mul_le_mul small bx (pos i).1.le d0
      nlinarith only [lb,cmp,dB,mp]
  have deviation (i : Fin m) :
      |w.x[i.val]*w.s[i.val]-w.μ| ≤ |q.x[i.val]*q.s[i.val]-q.μ|+E := by
    let x := q.x[i.val]
    let s := q.s[i.val]
    let a := w.x[i.val]-x
    let b := w.s[i.val]-s
    have differ : w.x[i.val]*w.s[i.val]-w.μ = ((x*s-q.μ)+x*b+s*a)+a*b := by
      rw [same]; dsimp only [a,b,x,s]; ring
    have ax : |x*b| ≤ B*δ := by
      rw [abs_mul]; exact mul_le_mul (bound i).1 (drift i).2 (abs_nonneg _) b0
    have sa : |s*a| ≤ B*δ := by
      rw [abs_mul]; exact mul_le_mul (bound i).2 (drift i).1 (abs_nonneg _) b0
    have ab : |a*b| ≤ δ := by
      rw [abs_mul]
      have h := mul_le_mul ((drift i).1.trans d1) (drift i).2 (abs_nonneg _) zero_le_one
      simpa using h
    rw [differ]
    change _ ≤ |x*s-q.μ|+E
    dsimp only [E]
    linarith only [abs_add_le ((x*s-q.μ)+x*b+s*a) (a*b),
      abs_add_le ((x*s-q.μ)+x*b) (s*a),abs_add_le (x*s-q.μ) (x*b),ax,sa,ab]
  have summ := sum_le_sum (s:=univ) fun i _ => deviation i
  rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at summ
  change productError w ≤ productError q+(m:ℚ)*E at summ
  refine ⟨same.symm ▸ mp,signs,central_of_error w (same.symm ▸ mp) ?_⟩
  rw [same]
  linarith

theorem advance_reset_near (C : Columns (Fin m) r) (full : independent C)
    (z w : Point m) (near : Near z) (B δ : ℚ) (b0 : 0 ≤ B) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (same : w.μ = (advance C z).value.μ)
    (bound : ∀ i : Fin m, |(advance C z).value.x[i.val]| ≤ B ∧
      |(advance C z).value.s[i.val]| ≤ B)
    (drift : ∀ i : Fin m, |w.x[i.val]-(advance C z).value.x[i.val]| ≤ δ ∧
      |w.s[i.val]-(advance C z).value.s[i.val]| ≤ δ)
    (mesh : 64*((m:ℚ)+1)*(2*B+1)*δ ≤ (advance C z).value.μ) : Near w :=
  perturb_near _ _ same (advance_near C full z near).1 (advance_near C full z near).2.1
    (advance_product_error C full z near) B δ b0 d0 d1 bound drift mesh


/-- Coordinates at the fixed feasible anchor lie in this interval. -/
def AnchorBox (base : Point m) :=
  ∀ i : Fin m, (1/2:ℚ) ≤ coordinates base.x i ∧ coordinates base.x i ≤ 1 ∧
    (1/2:ℚ) ≤ coordinates base.s i ∧ coordinates base.s i ≤ 1

/-- The two affine equations tie both coordinate sizes to a single
positive anchor, regardless of how many rounded steps preceded this
one. The bound only grows linearly in the number of coordinates. -/
theorem affine_coordinate_bound (C : Columns (Fin m) r) (base q : Point m)
    (anchor : AnchorBox base) (near : Near q) (small : q.μ ≤ 1)
    (primal : C.transpose *ᵥ coordinates q.x = C.transpose *ᵥ coordinates base.x)
    (dual : ∃ v, coordinates q.s = coordinates base.s + C *ᵥ v) (i : Fin m) :
    |q.x[i.val]| ≤ 6*(m:ℚ) ∧ |q.s[i.val]| ≤ 6*(m:ℚ) := by
  let x := coordinates q.x
  let s := coordinates q.s
  let u := coordinates base.x
  let v := coordinates base.s
  obtain ⟨w, hw⟩ := dual
  have orth : dotProduct x s - dotProduct x v = dotProduct u s - dotProduct u v := by
    rw [←dotProduct_sub,←dotProduct_sub]
    have sd : s-v = C *ᵥ w := by change coordinates q.s-coordinates base.s = _; rw [hw]; abel
    rw [sd,dotProduct_mulVec,dotProduct_mulVec,←mulVec_transpose,←mulVec_transpose]
    change dotProduct (C.transpose *ᵥ coordinates q.x) _ = _
    rw [primal]
  have near2 (j : Fin m) : x j*s j ≤ 2 := by
    let t := (x j*s j-q.μ)/q.μ
    have one : t^2 ≤ 1/64 :=
      (single_le_sum (f := fun j : Fin m => ((x j*s j-q.μ)/q.μ)^2) (fun _ _ => sq_nonneg _)
        (mem_univ j)).trans near.2.2
    have ub : t ≤ 1/8 := by by_contra! high; nlinarith [sq_nonneg (t-1/8)]
    have h := (div_le_iff₀ near.1).mp ub
    linarith
  have negx (j : Fin m) : 0 ≤ x j := (near.2.1 j).1.le
  have negs (j : Fin m) : 0 ≤ s j := (near.2.1 j).2.le
  have negu (j : Fin m) : 0 ≤ u j := by linarith [(anchor j).1]
  have negv (j : Fin m) : 0 ≤ v j := by linarith [(anchor j).2.2.1]
  have base1 (j : Fin m) : u j*v j ≤ 1 := by
    simpa using mul_le_mul (anchor j).2.1 (anchor j).2.2.2 (negv j) zero_le_one
  have nxv : 0 ≤ dotProduct x v := sum_nonneg fun j _ => mul_nonneg (negx j) (negv j)
  have nus : 0 ≤ dotProduct u s := sum_nonneg fun j _ => mul_nonneg (negu j) (negs j)
  have xs : dotProduct x s ≤ 2*(m:ℚ) := by
    simpa only [dotProduct,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      sum_le_sum (s:=univ) (fun j _ => near2 j)
  have uv : dotProduct u v ≤ (m:ℚ) := by
    simpa only [dotProduct,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) (fun j _ => base1 j)
  have xv : x i*v i ≤ dotProduct x v :=
    single_le_sum (fun j _ => mul_nonneg (negx j) (negv j)) (mem_univ i)
  have us : u i*s i ≤ dotProduct u s :=
    single_le_sum (fun j _ => mul_nonneg (negu j) (negs j)) (mem_univ i)
  change |x i| ≤ _ ∧ |s i| ≤ _
  rw [abs_of_nonneg (negx i),abs_of_nonneg (negs i)]
  constructor
  · have half := mul_le_mul_of_nonneg_left (anchor i).2.2.1 (negx i)
    change x i*(1/2:ℚ) ≤ x i*v i at half
    linarith
  · have half := mul_le_mul_of_nonneg_right (anchor i).1 (negs i)
    change (1/2:ℚ)*s i ≤ u i*s i at half
    linarith

open private dev_coord from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialStart
open private PhaseOne.swapped from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

theorem swapped_box {n : ℕ} (p : Fin n → ℚ) (K : ℚ) (large : 16 ≤ K)
    (nonzero : 0 < InitialBox.l1 p) : AnchorBox (PhaseOne.swapped p K) := by
  let D := 2*K*InitialBox.l1 p
  have largeD : 32*InitialBox.l1 p ≤ D := by
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right large nonzero.le]
  have Dpos : 0 < D := by linarith
  intro i
  have b := abs_le.mp (dev_coord p i)
  have lo : -(1/8:ℚ) ≤ deviation p i/D := (le_div_iff₀ Dpos).mpr (by linarith)
  have hi : deviation p i/D ≤ (1/8:ℚ) := (div_le_iff₀ Dpos).mpr (by linarith)
  change (1/2:ℚ) ≤ (start p K).s[i.val] ∧ (start p K).s[i.val] ≤ 1 ∧
    (1/2:ℚ) ≤ (start p K).x[i.val] ∧ (start p K).x[i.val] ≤ 1
  simp only [start,Vector.getElem_replicate,Vector.getElem_ofFn]
  change (1/2:ℚ) ≤ 2/3 ∧ (2/3:ℚ) ≤ 1 ∧ 1/2 ≤ 2/3+deviation p i/D ∧
    2/3+deviation p i/D ≤ 1
  exact ⟨by norm_num,by norm_num,by linarith,by linarith⟩


open AlgorithmArithmeticSparse.Newton.Schedule (factor block steps)

/-- Across a whole scheduled block at least a quarter of the current
parameter remains. Bernoulli's inequality on each half-block gives a
factor of one half. -/
theorem block_lower (m : ℕ) : (1/4:ℚ) ≤ (factor .decay m)^(block m) := by
  let t := 50*(m.sqrt+1)
  have splitB : block m = t+t := by dsimp [block,t]; omega
  have pos : 0 < (t:ℚ) := by exact_mod_cast (show 0<t by dsimp [t]; omega)
  have stepsize : (t:ℚ)*rate m=1/2 := by
    rw [rate,splitB,Nat.cast_add]
    field_simp
    ring
  have bern := one_add_mul_le_pow (show (-2:ℚ) ≤ -rate m by linarith [(rate_spec m).2.1]) t
  have half : (1/2:ℚ) ≤ (factor .decay m)^t := by
    change 1/2 ≤ (1 + -rate m)^t
    linarith
  have sq := mul_le_mul half half (by norm_num) (le_trans (by norm_num) half)
  rw [splitB,pow_add]
  norm_num at sq ⊢
  exact sq

/-- The grid precision is logarithmic in the dimension and in the
requested reduction ratio. It is fixed once for the entire run. -/
def gridBits (m : ℕ) (ratio : ℚ) :=
  12 + 3*(m+1).size + 2*Nat.clog 2 ⌈ratio⌉₊

theorem gridBits_spec (m : ℕ) (ratio : ℚ) (t : ℕ) (within : t ≤ steps m ratio) :
    let δ := (m:ℚ)/(2:ℚ)^(gridBits m ratio)
    δ ≤ 1 ∧ 64*((m:ℚ)+1)*(12*m+1)*δ ≤ (factor .decay m)^t*(4/9) := by
  let b := Nat.clog 2 ⌈ratio⌉₊
  let j := (m+1).size
  have f0 := AlgorithmArithmeticSparse.Newton.Schedule.factor_pos .decay m
  have f1 : factor .decay m ≤ 1 := by
    change 1 + -rate m ≤ 1
    linarith [(rate_spec m).1]
  have low : (1/4:ℚ)^b ≤ (factor .decay m)^t := calc
    _ ≤ ((factor .decay m)^(block m))^b :=
      pow_le_pow_left₀ (by norm_num) (block_lower m) b
    _ = (factor .decay m)^(steps m ratio) := by rw [steps,pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one f0.le f1 within
  let D := (2:ℚ)^j
  let P := (4:ℚ)^b
  have d0 : 0 < D := by dsimp [D]; positivity
  have p1 : 1 ≤ P := one_le_pow₀ (by norm_num) 
  have p0 : 0 < P := by linarith
  have dim : (m:ℚ)+1 ≤ D := by
    change (m:ℚ)+1 ≤ (2:ℚ)^(m+1).size
    exact_mod_cast (Nat.lt_size_self (m+1)).le
  have dm : 0 ≤ (m:ℚ) := by positivity
  have cub : ((m:ℚ)+1)^3 ≤ D^3 := pow_le_pow_left₀ (by positivity) dim 3
  have denom : (2:ℚ)^(gridBits m ratio) = 4096*D^3*P := by
    unfold gridBits
    rw [pow_add,pow_add,Nat.mul_comm 3 _,pow_mul,Nat.mul_comm 2 _]
    change (2:ℚ)^12*D^3*2^(b*2) = _
    rw [Nat.mul_comm b 2,pow_mul]
    norm_num [P]
  have lb : 1/P ≤ (factor .decay m)^t := by simpa only [div_pow,one_pow,P] using low
  change (m:ℚ)/_ ≤ 1 ∧ 64*((m:ℚ)+1)*(12*m+1)*((m:ℚ)/_) ≤ _
  rw [denom]
  have d3 : 1 ≤ D^3 := one_le_pow₀ (by linarith)
  have dmp : 0 < 4096*D^3*P := by positivity
  constructor
  · apply (div_le_iff₀ dmp).mpr
    have amp := mul_le_mul_of_nonneg_left p1 (by positivity : 0≤4096*D^3)
    nlinarith [sq_nonneg ((m:ℚ)+1),mul_nonneg dm (sq_nonneg (m:ℚ))]
  · apply le_trans _ (mul_le_mul_of_nonneg_right lb (by norm_num : (0:ℚ)≤4/9))
    rw [←mul_div_assoc,div_le_iff₀ dmp]
    have cancel : 1/P*(4/9)*(4096*D^3*P) = 4/9*(4096*D^3) := by
      field_simp
      ring
    rw [cancel]
    nlinarith only [cub,dm,sq_nonneg (m:ℚ),mul_nonneg dm (sq_nonneg (m:ℚ))]

end Multiflow.AlgorithmArithmetic.InitialCentral.RepairRounding
