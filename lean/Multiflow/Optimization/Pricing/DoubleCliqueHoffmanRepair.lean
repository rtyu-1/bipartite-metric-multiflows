import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportDenominator
import Mathlib.Algebra.Order.Field.Basic

/-! A bounded correction to a signed feasible point. In a fixed orthant,
peel normalized basic nullvectors, clipping each coefficient at a threshold
set by an integer minor bound. No assumption of full row rank is required. -/
namespace Multiflow.DoubleClique.HoffmanRepair
open Finset
variable {E d : ℕ}

private theorem thin {I V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : I → V) (s : Finset I) (a : I → ℚ) (positive : ∀ i ∈ s, 0 < a i) :
    ∃ (t : Finset I) (b : I → ℚ), t ⊆ s ∧ (∀ i ∈ t, 0 < b i) ∧
      LinearIndependent ℚ (fun i : t => v i) ∧
      ∑ i ∈ t, b i • v i = ∑ i ∈ s, a i • v i := by
  classical
  by_cases ind : LinearIndependent ℚ (fun i : s => v i)
  · exact ⟨s,a,Subset.rfl,positive,ind,rfl⟩
  obtain ⟨δ,rel,j,hj⟩ := Fintype.not_linearIndependent_iff.mp ind
  let d (i : I) : ℚ := if h : i ∈ s then
    (if 0 < δ j then δ ⟨i,h⟩ else -δ ⟨i,h⟩) else 0
  have zero : ∑ i ∈ s, d i • v i = 0 := by
    rw [← s.sum_coe_sort]
    by_cases sign : 0 < δ j
    · simpa [d,sign] using rel
    · simpa [d,sign,neg_smul,sum_neg_distrib] using congrArg Neg.neg rel
  have increasing : 0 < d j := by
    by_cases sign : 0 < δ j
    · simp [d,sign]
    · simpa [d,sign] using lt_of_le_of_ne (le_of_not_gt sign) hj
  let up := s.filter (fun i => 0 < d i)
  obtain ⟨k,kmem,minimal⟩ := up.exists_min_image (fun i => a i / d i)
    ⟨j,mem_filter.mpr ⟨j.property,increasing⟩⟩
  have hk : k ∈ s ∧ 0 < d k := mem_filter.mp kmem
  let step := a k / d k
  have hstep : 0 ≤ step := (div_pos (positive k hk.1) hk.2).le
  let b (i : I) := a i - step * d i
  have nonneg (i) (hi : i ∈ s) : 0 ≤ b i := by
    by_cases hp : 0 < d i
    · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (minimal i (mem_filter.mpr ⟨hi,hp⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hstep (le_of_not_gt hp)).trans
        (positive i hi).le)
  let t := s.filter (fun i => 0 < b i)
  have sub : t ⊆ s := filter_subset _ _
  have dead : b k = 0 := by simp [b,step,hk.2.ne']
  have size : t.card < s.card := card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr
    ⟨k,hk.1,fun h => (mem_filter.mp h).2.ne' dead⟩)
  have eqn : ∑ i ∈ t, b i • v i = ∑ i ∈ s, a i • v i := by
    rw [sum_subset sub (fun i hi ht => by
      have z : b i = 0 := le_antisymm
        (le_of_not_gt (fun pos => ht (mem_filter.mpr ⟨hi,pos⟩))) (nonneg i hi)
      rw [z,zero_smul])]
    simp only [b,sub_smul,mul_smul,sum_sub_distrib,←smul_sum,zero,smul_zero,sub_zero]
  obtain ⟨u,c,us,pos,hi,eq⟩ := thin v t b (fun i h => (mem_filter.mp h).2)
  exact ⟨u,c,us.trans sub,pos,hi,eq.trans eqn⟩
termination_by s.card
decreasing_by exact size


private abbrev IMat (E d : ℕ) := Matrix (Fin E) (Fin d) ℤ

private def act (A : IMat E d) (z : Fin d → ℚ) (e : Fin E) := ∑ i, z i * (A e i : ℚ)

private def active (z : Fin d → ℚ) := univ.filter fun i => 0 < z i

/-- A nonzero nonnegative nullvector contains a normalized basic direction.
All the positive coordinates of this direction are bounded away from zero
by a common denominator depending only on the matrix height and row count. -/
private theorem direction (A : IMat E d) (M : ℕ) (one : 1 ≤ M) (small : ∀ e i, |A e i| ≤ M)
    (z : Fin d → ℚ) (nn : ∀ i, 0 ≤ z i) (kernel : ∀ e, act A z e = 0)
    (nz : (active z).Nonempty) :
    ∃ (g : Fin d → ℚ) (D : ℕ), 0 < D ∧ D ≤ (E+1).factorial*((E+1)*M^2+1)^(E+1) ∧
      (∑ i, g i) = 1 ∧ (∀ e, act A g e = 0) ∧
      ∀ i, 0 ≤ g i ∧ (0 < g i → 0 < z i ∧ 1 ≤ g i * D) := by
  classical
  let B : IMat (E+1) d := Fin.cases (fun _ => 1) (fun e => A e)
  let col (i : Fin d) (e : Fin (E+1)) : ℚ := B e i
  let S := active z
  let Z := ∑ i, z i
  have pos : 0 < Z := by
    obtain ⟨j,hj⟩ := nz
    exact (mem_filter.mp hj).2.trans_le (single_le_sum (fun i _ => nn i) (mem_univ j))
  let a := fun i => z i/Z
  have ap : ∀ i ∈ S, 0 < a i := fun i hi => div_pos (mem_filter.mp hi).2 pos
  let target : Fin (E+1) → ℤ := Fin.cases 1 (fun _ => 0)
  have rep (e : Fin (E+1)) : ∑ i ∈ S, a i * col i e = (target e : ℚ) := by
    rw [sum_subset (subset_univ _) (fun i _ hi => by
      have eq : z i = 0 := le_antisymm (le_of_not_gt (fun hz => hi (mem_filter.mpr ⟨mem_univ _,hz⟩))) (nn _)
      simp [a,eq])]
    refine Fin.cases ?_ (fun e => ?_) e
    · change (∑ i, (z i/Z)*(1:ℤ)) = (1:ℤ)
      simp only [Int.cast_one,mul_one,div_eq_mul_inv,←Finset.sum_mul]
      exact mul_inv_cancel₀ pos.ne'
    · change (∑ i, z i / Z * (A e i : ℚ)) = 0
      simp_rw [div_mul_eq_mul_div,div_eq_mul_inv,←Finset.sum_mul]
      rw [show (∑ i, z i*(A e i : ℚ)) = 0 from kernel e,zero_mul]
  obtain ⟨t,b,sub,bp,ind,same⟩ := thin col S a ap
  let idx := (Fintype.equivFin t).symm
  let T : IMat (E+1) (Fintype.card t) := fun e j => B e (idx j)
  let f := Int.castRingHom ℚ
  let x := fun j => b (idx j)
  have bnd (e j) : |T e j| ≤ M := by
    refine Fin.cases ?_ (fun e => ?_) e
    · change |(1:ℤ)| ≤ (M:ℤ)
      simpa using (show (1:ℤ) ≤ M by exact_mod_cast one)
    · exact small _ _
  have indep : LinearIndependent ℚ (T.map f).col := ind.comp idx idx.injective
  have same' (e) : ∑ i ∈ t, b i * col i e = (target e : ℚ) := by
    have h := congrFun same e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h.trans (rep e)
  have equation : (T.map f).mulVec x = f ∘ target := by
    funext e
    change (∑ j, (B e (idx j):ℚ) * b (idx j)) = _
    simp_rw [mul_comm (B e _ : ℚ)]
    exact (idx.sum_comp (fun i : t => b i * col i e)).trans
      ((t.sum_coe_sort (fun i => b i * col i e)).trans (same' e))
  obtain ⟨D,Dpos,Dsize,integral⟩ := SupportExactness.basic_denominator_of_bound M T target x bnd indep equation
  let g := fun i => if i ∈ t then b i else 0
  have lift (e) : (∑ i, g i * col i e) = (target e : ℚ) := by
    simpa [g,ite_mul] using same' e
  refine ⟨g,D,Dpos,Dsize,?_,fun e => ?_,fun i => ?_⟩
  · simpa [col,B,target] using lift 0
  · exact lift e.succ
  · by_cases ht : i ∈ t
    · have positive := bp i ht
      refine ⟨by simpa [g,ht] using positive.le,fun _ => ⟨(mem_filter.mp (sub ht)).2,?_⟩⟩
      obtain ⟨w,hw⟩ := integral (idx.symm ⟨i,ht⟩)
      have hw' : b i * D = (w : ℚ) := by simpa [x] using hw
      have wp : (0:ℚ) < w := hw' ▸ mul_pos positive (by exact_mod_cast Dpos)
      have wi : (1:ℤ) ≤ w := by exact_mod_cast (show (0:ℤ) < w by exact_mod_cast wp)
      simpa [g,ht,hw'] using (show (1:ℚ) ≤ w by exact_mod_cast wi)
    · simp [g,ht]

/-- Clip a nonnegative nullvector while preserving each coordinate up to
the requested threshold. The number of peeled rays is at most its support. -/
private theorem clip (A : IMat E d) (M : ℕ) (one : 1 ≤ M) (small : ∀ e i, |A e i| ≤ M)
    (z : Fin d → ℚ) (nn : ∀ i, 0 ≤ z i) (kernel : ∀ e, act A z e = 0)
    (h : ℚ) (hn : 0 ≤ h) :
    ∃ w : Fin d → ℚ, (∀ e, act A w e = 0) ∧
      ∀ i, min h (z i) ≤ w i ∧ w i ≤ z i ∧
        w i ≤ ((active z).card:ℚ) * ((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) * h := by
  classical
  let B := (E+1).factorial*((E+1)*M^2+1)^(E+1)
  by_cases nz : (active z).Nonempty
  · obtain ⟨g,D,Dpos,Dsize,total,ker,prop⟩ := direction A M one small z nn kernel nz
    let t := active g
    have someg : t.Nonempty := by
      by_contra! no
      have ze (i) : g i = 0 := le_antisymm (le_of_not_gt (fun hi =>
        (show ¬ t.Nonempty from by simpa using no) ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)) (prop i).1
      simp [ze] at total
    obtain ⟨j,jmem,minimal⟩ := t.exists_min_image (fun i => z i/g i) someg
    have gj : 0 < g j := (mem_filter.mp jmem).2
    let a := z j/g j
    have ap : 0 < a := div_pos ((prop j).2 gj).1 gj
    have ga (i) : a * g i ≤ z i := by
      by_cases gp : 0 < g i
      · exact (le_div_iff₀ gp).mp (minimal i (mem_filter.mpr ⟨mem_univ i,gp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ap.le (le_of_not_gt gp)).trans (nn i)
    let rem := fun i => z i - a*g i
    have remnn (i) : 0 ≤ rem i := sub_nonneg.mpr (ga i)
    have remker (e) : act A rem e = 0 := by
      simp only [act,rem,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum] at *
      rw [kernel,ker,mul_zero,sub_zero]
    have jr : rem j = 0 := by simp [rem,a,gj.ne']
    have sub : active rem ⊆ active z := by
      intro i hi
      have := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ i,this.trans_le (sub_le_self _ (mul_nonneg ap.le (prop i).1))⟩
    have fewer : (active rem).card < (active z).card := by
      apply card_lt_card (ssubset_iff_of_subset sub |>.mpr ?_)
      exact ⟨j,mem_filter.mpr ⟨mem_univ j,((prop j).2 gj).1⟩,fun hm => (mem_filter.mp hm).2.ne' jr⟩
    obtain ⟨w,kw,ranges⟩ := clip A M one small rem remnn remker h hn
    let s := min a ((D:ℚ)*h)
    have sn : 0 ≤ s := le_min ap.le (mul_nonneg (Nat.cast_nonneg _) hn)
    refine ⟨fun i => s*g i+w i,fun e => ?_,fun i => ?_⟩
    · simp only [act,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum] at *
      rw [ker,kw,mul_zero,zero_add]
    · dsimp only
      obtain ⟨lower,upper,short⟩ := ranges i
      have wn : 0 ≤ w i := (le_min hn (remnn i)).trans lower
      have gi := (prop i).1
      have gu : g i ≤ 1 := total ▸ single_le_sum (fun j _ => (prop j).1) (mem_univ i)
      have sg : s*g i ≤ a*g i := mul_le_mul_of_nonneg_right (min_le_left ..) gi
      have smallStep : s*g i ≤ (B:ℚ)*h := calc
        _ ≤ s*1 := mul_le_mul_of_nonneg_left gu sn
        _ ≤ (D:ℚ)*h := by simp [s]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Dsize) hn
      have budget : ((active rem).card:ℚ)+1 ≤ (active z).card := by exact_mod_cast fewer
      have fin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg B)) hn
      change w i ≤ (active rem).card*(B:ℚ)*h at short
      refine ⟨?_,by dsimp only [rem] at upper; linarith,?_⟩
      · by_cases clipped : a ≤ (D:ℚ)*h
        · have sa : s=a := min_eq_left clipped
          rw [sa]
          rcases le_total h (rem i) with le|le
          · rw [min_eq_left le] at lower
            exact (min_le_left ..).trans (by linarith [mul_nonneg ap.le gi])
          · rw [min_eq_right le] at lower
            exact (min_le_right ..).trans (by dsimp only [rem] at lower; linarith)
        · have sa : s=(D:ℚ)*h := min_eq_right (le_of_not_ge clipped)
          by_cases gp : 0 < g i
          · have enough := mul_le_mul_of_nonneg_right ((prop i).2 gp).2 hn
            rw [sa]
            exact (min_le_left ..).trans (by nlinarith only [enough,wn])
          · have zero := le_antisymm (le_of_not_gt gp) gi
            simpa [rem,zero] using lower
      · change _ ≤ (active z).card*(B:ℚ)*h
        nlinarith only [fin,smallStep,short]
  · refine ⟨z,kernel,fun i => ⟨min_le_right ..,le_rfl,?_⟩⟩
    have zero := le_antisymm (le_of_not_gt (fun hi => nz ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)) (nn i)
    rw [zero]
    positivity
termination_by (active z).card
decreasing_by exact fewer


/-- A graph-height Hoffman bound on any selected set of sign constraints.
For a signed exact solution `x`, feasibility at the same right hand side
guarantees a rational nullspace correction to violations of size at most
`h`. Its coordinate bound is independent of both `x` and the capacity
magnitudes. Rows and columns may be dependent or empty. -/
theorem bounded_correction_on (A : Matrix (Fin E) (Fin d) ℤ) (M : ℕ) (one : 1 ≤ M)
    (small : ∀ e i, |A e i| ≤ M) (P : Fin d → Prop) (x y : Fin d → ℚ)
    (same : (A.map (Int.castRingHom ℚ)).mulVec x = (A.map (Int.castRingHom ℚ)).mulVec y)
    (feasible : ∀ i, P i → 0 ≤ y i) (h : ℚ) (hn : 0 ≤ h) (defect : ∀ i, P i → -h ≤ x i) :
    ∃ v : Fin d → ℚ, (A.map (Int.castRingHom ℚ)).mulVec v = 0 ∧
      (∀ i, P i → 0 ≤ x i + v i) ∧
      ∀ i, |v i| ≤ (d:ℚ) * ((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) * h := by
  let z := fun i => |y i - x i|
  let C : IMat E d := fun e i => if x i ≤ y i then A e i else -A e i
  have bound e i : |C e i| ≤ M := by
    dsimp only [C]
    split_ifs <;> simpa using small e i
  have zero e : act C z e = 0 := by
    have f (i) : z i * (C e i : ℚ) = (A e i : ℚ) * (y i - x i) := by
      by_cases c : x i ≤ y i
      · simp [C,z,c,abs_of_nonneg (sub_nonneg.mpr c),mul_comm]
      · simp [C,z,c,abs_of_neg (sub_neg.mpr (lt_of_not_ge c)),mul_comm]
        ring
    simp only [act,f,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun same e).symm
  obtain ⟨w,zero,range⟩ := clip C M one bound z (fun i => abs_nonneg _) zero h hn
  let v := fun i => if x i ≤ y i then w i else -w i
  refine ⟨v,?_,fun i hi => ?_,fun i => ?_⟩
  · funext e
    change (∑ i, (A e i:ℚ)*v i) = 0
    rw [←zero e]
    apply sum_congr rfl
    intro i _
    by_cases c : x i ≤ y i <;> simp [C,v,c,mul_comm]
  · obtain ⟨lo,up,_⟩ := range i
    have yf := feasible i hi
    have xh := defect i hi
    by_cases c : x i ≤ y i
    · simp only [v,if_pos c,z,abs_of_nonneg (sub_nonneg.mpr c)] at lo ⊢
      have m : -x i ≤ min h (y i - x i) := le_min (by linarith) (by linarith)
      linarith
    · simp only [v,if_neg c,z,abs_of_neg (sub_neg.mpr (lt_of_not_ge c))] at up ⊢
      linarith
  · have wn : 0 ≤ w i := (le_min hn (abs_nonneg _)).trans (range i).1
    have card : (active z).card ≤ d := by simpa using (card_le_univ (active z))
    have size : ((active z).card:ℚ) ≤ (d:ℚ) := by exact_mod_cast card
    have absVal : |v i| = w i := by dsimp [v]; split <;> simp [abs_of_nonneg wn]
    rw [absVal]
    exact (range i).2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size (by positivity)) hn)

/-- In a positive-error round the scaled correction is in the unit box.
Clipping a lower coordinate bound at `-1` preserves that witness. -/
theorem unit_box (A : Matrix (Fin E) (Fin d) ℤ) (M : ℕ) (one : 1 ≤ M)
    (small : ∀ e i, |A e i| ≤ M) (P : Fin d → Prop) (x y : Fin d → ℚ)
    (same : (A.map (Int.castRingHom ℚ)).mulVec x = (A.map (Int.castRingHom ℚ)).mulVec y)
    (feasible : ∀ i, P i → 0 ≤ y i) (h K : ℚ) (hp : 0 < h) (kp : 0 < K)
    (budget : (d:ℚ) * ((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) ≤ K)
    (defect : ∀ i, P i → -h ≤ x i) :
    ∃ u : Fin d → ℚ, (A.map (Int.castRingHom ℚ)).mulVec u = 0 ∧
      (∀ i, |u i| ≤ 1) ∧ ∀ i, P i → max (-1) (-x i / (K*h)) ≤ u i := by
  obtain ⟨v,ker,valid,bound⟩ := bounded_correction_on A M one small P x y same feasible h hp.le defect
  have scale := mul_pos kp hp
  let u := fun i => v i/(K*h)
  have box (i) : |u i| ≤ 1 := by
    change |v i / (K*h)| ≤ 1
    rw [abs_div,abs_of_pos scale,div_le_iff₀ scale,one_mul]
    exact (bound i).trans (mul_le_mul_of_nonneg_right budget hp.le)
  refine ⟨u,?_,box,fun i hi => max_le (abs_le.mp (box i)).1 ?_⟩
  · funext e
    have zero := congrFun ker e
    change (∑ i, (A e i:ℚ)*v i) = 0 at zero
    change (∑ i, (A e i:ℚ)*(v i/(K*h))) = 0
    simp_rw [←mul_div_assoc,div_eq_mul_inv,←Finset.sum_mul]
    rw [zero,zero_mul]
  · exact div_le_div_of_nonneg_right (by linarith only [valid i hi]) scale.le

end Multiflow.DoubleClique.HoffmanRepair
