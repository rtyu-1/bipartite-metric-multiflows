import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialTolerance
import Mathlib.Algebra.Order.Field.Basic

/-! The short primal-dual Newton move used inside the initial boxed LP.
Orthogonality comes from the zero primal row displacement and a dual row-space
displacement. All updates and all certificates below are rational. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral
open Finset
variable {m : Nat}

private theorem normalized (u a b : Fin m → ℚ) (h : ℚ)
    (short : h≤1/100) (size : (m:ℚ)*h^2≤1/10000)
    (center : ∑ i,(u i-1)^2≤1/64)
    (step : ∀ i,u i*(a i+b i)=1-h-u i)
    (orth : ∑ i,u i*a i*b i=0) :
    (∀ i,|a i|<1/5 ∧ |b i|<1/5) ∧ (∑ i,|u i*a i*b i|) ≤ (1-h)/64 := by
  have lower (i : Fin m) : 7/8≤u i := by
    have own := (single_le_sum (f:=fun j=>(u j-1)^2) (fun _ _=>sq_nonneg _) (mem_univ i)).trans center
    by_contra! low
    nlinarith [mul_self_pos.mpr (ne_of_gt (show 0<7/8-u i by linarith))]
  have positive (i : Fin m) : 0≤u i := by linarith [lower i]
  have upper (i : Fin m) : (u i*(a i+b i))^2≤(5/4)*(u i-1)^2+5*h^2 := by
    rw [step];nlinarith [sq_nonneg (u i-1-4*h)]
  have bound : (∑ i,(u i*(a i+b i))^2)≤1/48 := by
    have add := sum_le_sum (s:=univ) fun i _=>upper i
    rw [sum_add_distrib,←mul_sum] at add
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at add
    nlinarith
  let W := ∑ i,u i*(a i+b i)^2
  let E := ∑ i,u i*((a i)^2+(b i)^2)
  have res (i : Fin m) : (7/8)*(u i*(a i+b i)^2) ≤ (u i*(a i+b i))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (lower i)) (mul_nonneg (positive i) (sq_nonneg (a i+b i)))]
  have wbound : W≤1/40 := by
    have cmp := sum_le_sum (s:=univ) fun i _=>res i
    rw [←mul_sum] at cmp
    change (7/8)*W≤_ at cmp
    linarith
  have eq : W=E := by
    have distribute : W = ∑ i,(u i*((a i)^2+(b i)^2)+2*(u i*a i*b i)) := by
      apply sum_congr rfl
      intro i _
      ring
    rwa [sum_add_distrib,←mul_sum,orth,mul_zero,add_zero] at distribute
  have energy := eq ▸ wbound
  have inside (i : Fin m) : u i*((a i)^2+(b i)^2)≤E :=
    single_le_sum (fun j _=>mul_nonneg (positive j) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ i)
  have boundStep (i : Fin m) : |a i|<1/5 ∧ |b i|<1/5 := by
    have low := mul_nonneg (sub_nonneg.mpr (lower i)) (add_nonneg (sq_nonneg (a i)) (sq_nonneg (b i)))
    have sqA : (a i)^2 < (1/5:ℚ)^2 := by nlinarith only [energy,inside i,low,sq_nonneg (b i)]
    have sqB : (b i)^2 < (1/5:ℚ)^2 := by nlinarith only [energy,inside i,low,sq_nonneg (a i)]
    constructor
    · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : 0≤(1/5:ℚ))).mp
      simpa only [sq_abs] using sqA
    · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : 0≤(1/5:ℚ))).mp
      simpa only [sq_abs] using sqB
  have two (i : Fin m) : 2*|u i*a i*b i| ≤ u i*((a i)^2+(b i)^2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (positive i)]
    have ab := sq_nonneg (|a i|-|b i|)
    have sa := sq_abs (a i)
    have sb := sq_abs (b i)
    nlinarith only [mul_nonneg (positive i) (show 0≤(a i)^2+(b i)^2-2 * |a i| * |b i| by nlinarith)]
  have cost := sum_le_sum (s:=univ) fun i _=>two i
  rw [←mul_sum] at cost
  change 2*(∑ i,|u i*a i*b i|)≤E at cost
  exact ⟨boundStep,by linarith⟩

/-- A step starting in the central 1/8-neighbourhood stays positive and
has total absolute product error at most μ'/64, before any rounding. -/
theorem newton_step (x s dx ds : Fin m → ℚ) (μ h : ℚ) (mp : 0<μ) (short : h≤1/100)
    (size : (m:ℚ)*h^2≤1/10000) (xp : ∀ i,0<x i) (sp : ∀ i,0<s i)
    (center : ∑ i,((x i*s i-μ)/μ)^2≤1/64)
    (step : ∀ i,s i*dx i+x i*ds i=(1-h)*μ-x i*s i)
    (orth : ∑ i,dx i*ds i=0) :
    (∀ i,0<x i+dx i ∧ 0<s i+ds i) ∧
    (∑ i,|(x i+dx i)*(s i+ds i)-(1-h)*μ|)≤(1-h)*μ/64 := by
  let u := fun i=>x i*s i/μ
  let a := fun i=>dx i/x i
  let b := fun i=>ds i/s i
  have cent : ∑ i,(u i-1)^2≤1/64 := by
    change _≤_
    simpa only [u,sub_div,div_self mp.ne'] using center
  have up (i) : u i*(a i+b i)=1-h-u i := by
    dsimp [u,a,b]
    field_simp [mp.ne',(xp i).ne',(sp i).ne']
    nlinarith [congrArg (fun z : ℚ=>z*(x i*s i)) (step i)]
  have prod (i) : u i*a i*b i=(dx i*ds i)/μ := by
    dsimp [u,a,b]
    field_simp [mp.ne',(xp i).ne',(sp i).ne']
    ring
  have perp : ∑ i,u i*a i*b i=0 := by
    simp_rw [prod,div_eq_mul_inv]
    rw [←sum_mul,orth,zero_mul]
  obtain ⟨small,error⟩ := normalized u a b h short size cent up perp
  have sign (v z : ℚ) (pos : 0<v) (lt : |z/v|<1/5) : 0<v+z := by
    have hz : -(1/5:ℚ)*v<z := (lt_div_iff₀ pos).mp (abs_lt.mp lt).1
    linarith
  refine ⟨fun i=>⟨sign _ _ (xp i) (small i).1,sign _ _ (sp i) (small i).2⟩,?_⟩
  have post (i) : |(x i+dx i)*(s i+ds i)-(1-h)*μ|=μ*|u i*a i*b i| := by
    have e : (x i+dx i)*(s i+ds i)-(1-h)*μ = dx i*ds i := by nlinarith [step i]
    rw [e,prod,abs_div,abs_of_pos mp]
    field_simp
  simp_rw [post]
  rw [←mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left error mp.le]

end Multiflow.AlgorithmArithmetic.InitialCentral
