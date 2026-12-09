import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceProgress
import Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Reduce a feasible pool to independent physical rays without decreasing its reward. -/
namespace Multiflow.DoubleClique.SupportExactness
open Finset CapacityRays RawPriceProgress
open private sees_edge from Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
variable {n m : ℕ} {G : Network n m}

private theorem mass_pos (r : Ray G) : 0 < ∑ e, column r e := by
  obtain ⟨e,h⟩ : ∃ e : Fin G.nE, 0 < column r e := by
    cases r with
    | path p =>
      obtain ⟨e,h⟩ := sees_edge p
      exact ⟨e,by simp [column,Ray.column,h]⟩
    | slack e => exact ⟨e,by simp [column,Ray.column]⟩
  exact h.trans_le (single_le_sum (f:=column r) (fun i _ => Nat.cast_nonneg _) (mem_univ e))

/-- Given a dependence on active columns, its coefficients have both signs:
sum the edge coordinates and use the positive total incidence of each ray. -/
private theorem positive_entry {I : Type*} [Fintype I] (r : I → Ray G) (d : I → ℚ)
    (nz : ∃ i, d i ≠ 0) (rel : ∑ i, d i • column (r i) = 0) : ∃ i, 0 < d i := by
  by_contra! nonpos
  have eq : ∑ i, d i * (∑ e, column (r i) e) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_eq_zero
    intro e _
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun rel e
  obtain ⟨k,hk⟩ := nz
  have per := (sum_eq_zero_iff_of_nonpos
    (fun i (_ : i ∈ univ) => mul_nonpos_of_nonpos_of_nonneg (nonpos i) (mass_pos _).le)).mp eq k (mem_univ k)
  exact hk ((mul_eq_zero.mp per).resolve_right (mass_pos _).ne')

/-- Eliminate a dependency in the sign that preserves or improves the
objective. The ratios only involve positive current weights. -/
theorem thin {I : Type*} (r : I → Ray G) (s : Finset I) (a : I → ℚ)
    (positive : ∀ i ∈ s, 0 < a i) :
    ∃ (t : Finset I) (b : I → ℚ), t ⊆ s ∧ (∀ i ∈ t, 0 < b i) ∧
      LinearIndependent ℚ (fun i : t => column (r i)) ∧
      (∑ i ∈ t, b i • column (r i)) = (∑ i ∈ s, a i • column (r i)) ∧
      (∑ i ∈ s, a i * (2*(r i).reward : ℚ)) ≤ ∑ i ∈ t, b i * (2*(r i).reward : ℚ) := by
  classical
  by_cases ind : LinearIndependent ℚ (fun i : s => column (r i))
  · exact ⟨s,a,Subset.rfl,positive,ind,rfl,le_rfl⟩
  obtain ⟨δ,rel,j,hj⟩ := Fintype.not_linearIndependent_iff.mp ind
  let gain (v : s → ℚ) := ∑ i, v i * (2*(r i).reward : ℚ)
  let dir (i : s) := if gain δ ≤ 0 then δ i else -δ i
  have dz : ∑ i : s, dir i • column (r i) = 0 := by
    by_cases h : gain δ ≤ 0
    · simpa [dir,h] using rel
    · simpa [dir,h,neg_smul,sum_neg_distrib] using congrArg Neg.neg rel
  have dn : dir j ≠ 0 := by by_cases h : gain δ ≤ 0 <;> simp [dir,h,hj]
  obtain ⟨u,hu⟩ := positive_entry (fun i : s => r i) dir ⟨j,dn⟩ dz
  have dg : gain dir ≤ 0 := by
    by_cases h : gain δ ≤ 0
    · simpa only [dir,if_pos h] using h
    · have e : gain dir = -gain δ := by
        unfold gain
        simp only [dir,if_neg h,neg_mul,Finset.sum_neg_distrib]
      rw [e]; linarith
  let d (i : I) := if h : i ∈ s then dir ⟨i,h⟩ else 0
  have zero : ∑ i ∈ s, d i • column (r i) = 0 := by
    rw [← s.sum_coe_sort]; simpa [d] using dz
  have gain_nonpos : ∑ i ∈ s, d i * (2*(r i).reward : ℚ) ≤ 0 := by
    rw [← s.sum_coe_sort]; simpa [d,gain] using dg
  let up := s.filter (fun i => 0 < d i)
  obtain ⟨k,kmem,minimal⟩ := up.exists_min_image (fun i => a i / d i)
    ⟨u,mem_filter.mpr ⟨u.property,by simpa [d] using hu⟩⟩
  obtain ⟨ks,kpos⟩ := mem_filter.mp kmem
  let step := a k / d k
  have hstep : 0 ≤ step := (div_pos (positive k ks) kpos).le
  let b (i : I) := a i - step * d i
  have nonneg (i) (hi : i ∈ s) : 0 ≤ b i := by
    by_cases hp : 0 < d i
    · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (minimal i (mem_filter.mpr ⟨hi,hp⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hstep (le_of_not_gt hp)).trans
        (positive i hi).le)
  let t := s.filter (fun i => 0 < b i)
  have sub : t ⊆ s := filter_subset _ _
  have dead : b k = 0 := by simp [b,step,kpos.ne']
  have size : t.card < s.card := card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr
    ⟨k,ks,fun h => (mem_filter.mp h).2.ne' dead⟩)
  have gone (i) (hi : i ∈ s) (ht : i ∉ t) : b i = 0 :=
    le_antisymm (le_of_not_gt (fun pos => ht (mem_filter.mpr ⟨hi,pos⟩))) (nonneg i hi)
  have eqn : ∑ i ∈ t, b i • column (r i) = ∑ i ∈ s, a i • column (r i) := by
    rw [sum_subset sub (fun i hi ht => by rw [gone i hi ht,zero_smul])]
    simp only [b,sub_smul,mul_smul,sum_sub_distrib,←smul_sum,zero,smul_zero,sub_zero]
  have obj : (∑ i ∈ s, a i * (2*(r i).reward : ℚ)) ≤ ∑ i ∈ t, b i * (2*(r i).reward : ℚ) := by
    rw [sum_subset sub (fun i hi ht => by rw [gone i hi ht,zero_mul])]
    simp only [b,sub_mul,mul_assoc,sum_sub_distrib,←Finset.mul_sum]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hstep gain_nonpos]
  obtain ⟨w,c,ws,pos,hi,eq,le⟩ := thin r t b (fun i h => (mem_filter.mp h).2)
  exact ⟨w,c,ws.trans sub,pos,hi,eq.trans eqn,obj.trans le⟩
termination_by s.card
decreasing_by exact size

/-- A reward-dominating basic solution using only rays of the input list. -/
theorem thin_pool (rs : Pool G) (nn : ∀ z ∈ rs, 0 ≤ z.2) :
    ∃ out : Pool G,
      (∀ z ∈ out, z.1 ∈ rs.map Prod.fst) ∧ (∀ z ∈ out, 0 < z.2) ∧
      LinearIndependent ℚ (fun i : Fin out.length => column (out.get i).1) ∧
      (∀ e, represented out e = represented rs e) ∧ reward rs ≤ reward out := by
  classical
  let r (i : Fin rs.length) := (rs.get i).1
  let a (i : Fin rs.length) := (rs.get i).2
  let s := univ.filter (fun i => 0 < a i)
  obtain ⟨t,b,_,pos,ind,same,improve⟩ := thin r s a (fun _ h => (mem_filter.mp h).2)
  have zero (i : Fin rs.length) (hi : i ∉ s) : a i = 0 :=
    le_antisymm (le_of_not_gt (fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩)))
      (nn _ (rs.get_mem i))
  have full : ∑ i ∈ s, a i • column (r i) = ∑ i, a i • column (r i) :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [zero i hi,zero_smul])
  have fullR : ∑ i ∈ s, a i * (2*(r i).reward : ℚ) = ∑ i, a i * (2*(r i).reward : ℚ) :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [zero i hi,zero_mul])
  let idx := (Fintype.equivFin t).symm
  let out : Pool G := List.ofFn fun j => (r (idx j),b (idx j))
  let u : Fin out.length ≃ Fin (Fintype.card t) := finCongr List.length_ofFn
  have lookup (i : Fin out.length) : out.get i = (r (idx (u i)),b (idx (u i))) := by
    simp [out,u,List.get_eq_getElem]
    exact ⟨rfl,rfl⟩
  refine ⟨out,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact List.mem_map.mpr ⟨_,rs.get_mem (idx j),rfl⟩
  · intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact pos _ (idx j).property
  · simpa only [lookup] using (ind.comp idx idx.injective).comp u u.injective
  · intro e
    have rep := congrFun (same.trans full) e
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at rep
    have reidx := idx.sum_comp (fun i : t => b i * column (r i) e)
    rw [t.sum_coe_sort (fun i => b i * column (r i) e)] at reidx
    unfold represented
    rw [←List.ofFn_getElem_eq_map rs,Fin.sum_ofFn]
    simpa only [out,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,r,a,column,List.get_eq_getElem] using reidx.trans rep
  · have reidx := idx.sum_comp (fun i : t => b i * (2*(r i).reward : ℚ))
    rw [t.sum_coe_sort (fun i => b i * (2*(r i).reward : ℚ))] at reidx
    rw [fullR] at improve
    unfold reward
    rw [←List.ofFn_getElem_eq_map rs,Fin.sum_ofFn]
    simpa only [out,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,r,a,List.get_eq_getElem]
      using improve.trans_eq reidx.symm

end Multiflow.DoubleClique.SupportExactness
