import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRayStock
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Algebra.Rat
import Multiflow.Model.Duality.DoubleCliqueOptimalPrice

/-! Sparse rational certificates on the face selected by an optimal pinned label. -/
namespace Multiflow.DoubleClique.OptimalTightCone
open Finset CapacityRays Island
variable {n m : ℕ} {G : Network n m}

/-- Drop dependent active columns while keeping the represented vector fixed. -/
private theorem thin {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) (s : Finset I) (a : I → ℝ) (positive : ∀ i ∈ s, 0 < a i) :
    ∃ (t : Finset I) (b : I → ℝ), t ⊆ s ∧ (∀ i ∈ t, 0 < b i) ∧
      LinearIndependent ℝ (fun i : t => v i) ∧
      ∑ i ∈ t, b i • v i = ∑ i ∈ s, a i • v i := by
  classical
  by_cases ind : LinearIndependent ℝ (fun i : s => v i)
  · exact ⟨s,a,Subset.rfl,positive,ind,rfl⟩
  obtain ⟨δ,rel,j,hj⟩ := Fintype.not_linearIndependent_iff.mp ind
  let d (i : I) : ℝ := if h : i ∈ s then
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

/-- Independent integral columns representing an integral target have rational
coefficients. A rational-linear retraction supplies a second solution and
real linear independence identifies its coefficients with the first. -/
private theorem descend {I E : Type*} [Fintype I] (A : I → E → ℕ) (c : E → ℕ)
    (a : I → ℝ) (ind : LinearIndependent ℝ (fun i e => (A i e : ℝ)))
    (eqn : ∀ e, ∑ i, a i * (A i e : ℝ) = c e) :
    ∃ b : I → ℚ, (∀ i, (b i : ℝ) = a i) ∧ ∀ e, ∑ i, b i * (A i e : ℚ) = c e := by
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨g,left⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (by exact Rat.cast_injective))
  have rat (q : ℚ) : g (q : ℝ) = q := LinearMap.congr_fun left q
  let b (i : I) := g (a i)
  have sol (e : E) : ∑ i, b i * (A i e : ℚ) = c e := by
    have act (i : I) : g (a i * (A i e : ℝ)) = b i * (A i e : ℚ) := by
      rw [mul_comm,←nsmul_eq_mul, map_nsmul, nsmul_eq_mul,mul_comm]
    have h := congrArg g (eqn e)
    rw [map_sum] at h
    have nat (z : ℕ) : g (z : ℝ) = (z : ℚ) := by simpa using rat (z : ℚ)
    simpa only [act,nat] using h
  refine ⟨b,?_,sol⟩
  apply Fintype.linearIndependent_iffₛ.mp ind (fun i => (b i : ℝ)) a
  funext e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eqn]
  exact_mod_cast sol e

/-- An independent family of tight rays representing the target. All stored
coefficients are strictly positive. -/
structure Certificate (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) where
  size : ℕ
  bound : size ≤ G.nE
  ray : Fin size → Ray G
  weight : Fin size → ℚ
  positive : ∀ j, 0 < weight j
  tight : ∀ j, (ray j).Tight l
  independent : LinearIndependent ℝ (fun j e => ((ray j).column e : ℝ))
  capacity : ∀ e, ∑ j, weight j * ((ray j).column e : ℚ) = c e

private theorem compress {I : Type*} [Fintype I] (r : I → Ray G) (a : I → ℝ)
    (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) (nn : ∀ i, 0 ≤ a i)
    (tight : ∀ i, 0 < a i → (r i).Tight l)
    (rep : ∀ e, ∑ i, a i * ((r i).column e : ℝ) = c e) :
    Nonempty (Certificate G c l) := by
  classical
  let s := univ.filter (fun i => 0 < a i)
  let v (i : I) (e : Fin G.nE) := ((r i).column e : ℝ)
  obtain ⟨t,b,sub,pos,ind,same⟩ := thin v s a (fun _ h => (mem_filter.mp h).2)
  have full : ∑ i ∈ s, a i • v i = ∑ i, a i • v i := by
    apply sum_subset (subset_univ _)
    intro i hi hs
    have dead : a i = 0 := le_antisymm
      (le_of_not_gt (fun hp => hs (mem_filter.mpr ⟨hi,hp⟩))) (nn i)
    rw [dead,zero_smul]
  have realRep (e) : ∑ i : t, b i * ((r i).column e : ℝ) = c e := by
    rw [t.sum_coe_sort (fun i => b i * ((r i).column e : ℝ)), ← rep e]
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,v] using congrFun (same.trans full) e
  obtain ⟨q,cast,sol⟩ := descend (fun i : t => (r i).column) c (fun i => b i) ind realRep
  let idx := (Fintype.equivFin t).symm
  refine ⟨⟨Fintype.card t,?_,fun j => r (idx j),fun j => q (idx j),?_,?_,?_,?_⟩⟩
  · simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using ind.fintype_card_le_finrank
  · intro j
    exact (Rat.cast_pos (K:=ℝ)).mp ((cast (idx j)).symm ▸ pos _ (idx j).property)
  · intro j
    exact tight _ (mem_filter.mp (sub (idx j).property)).2
  · exact ind.comp idx idx.injective
  · intro e
    exact (idx.sum_comp (fun i : t => q i * ((r i).column e : ℚ))).trans (sol e)

/-- The stock may have arbitrary real weights. Positive-price edges are full
and positive routes are tight, yielding the input cone before compression. -/
theorem of_stock (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) (F : Stock G)
    (valid : Feasible G c F) (adm : Admissible G l) (opt : value F = dualCost G c l) :
    Nonempty (Certificate G c l) := by
  classical
  let r : Fin F.length ⊕ Fin G.nE → Ray G :=
    Sum.elim (fun i => .path (F.get i).1) Ray.slack
  let a : Fin F.length ⊕ Fin G.nE → ℝ :=
    Sum.elim (fun i => (F.get i).2) (fun e => ((c e : ℝ) - load F e)/2)
  apply compress r a c l
  · intro i
    cases i with
    | inl i => exact valid.1 _ (List.get_mem ..)
    | inr e => exact div_nonneg (sub_nonneg.mpr (valid.2 e)) (by norm_num)
  · intro i hp
    cases i with
    | inl i => exact tight_of_positive_weight adm valid opt _ (List.get_mem ..) hp
    | inr e =>
      change l e = 0
      apply le_antisymm _ (adm.1 e)
      by_contra! over
      have sat := full_of_positive_price adm valid opt over
      change 0 < ((c e : ℝ) - load F e)/2 at hp
      rw [sat] at hp
      linarith
  · intro e
    rw [Fintype.sum_sum_type]
    have paths : (∑ i : Fin F.length, a (.inl i) * ((r (.inl i)).column e : ℝ)) = load F e := by
      unfold load
      rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]
      apply sum_congr rfl
      intro i _
      cases use : (F.get i).1.uses e <;> simp [a,r,Ray.column,use,List.get_eq_getElem] at *
    rw [paths]
    simp [a,r,Ray.column,mul_ite]

/-- Every minimizing pinned label admits a sparse rational physical certificate. -/
theorem of_minimizer (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ)
    (f : Pinned G) (best : f ∈ minimizers G c) :
    Nonempty (Certificate G c (lengthOf (G := G) f.val)) := by
  obtain ⟨F,g,nonneg,cap,eqn⟩ := pinned_minmax G hn hm (fun e => (c e : ℝ))
    (fun e => Nat.cast_nonneg _)
  have valid : Feasible G c F := ⟨nonneg,cap⟩
  have adm := pinned_admissible f.val f.property
  apply of_stock c _ F valid adm
  change value F = pinnedCost c g at eqn
  exact (weakDuality adm valid).antisymm (((mem_minimizers c f).mp best g).trans_eq eqn.symm)

def Certificate.pool {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Certificate G c l) :
    Pool G := List.ofFn fun i => (S.ray i,S.weight i)

/-- Reading the positive path rows yields an optimal physical stock on at
most one rational row per original edge, with the chosen label's value. -/
theorem Certificate.stock_spec {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Certificate G c l)
    (adm : Admissible G l) :
    (rationalStock S.pool).length ≤ G.nE ∧ Optimal G c (stock S.pool) ∧
      value (stock S.pool) = dualCost G c l := by
  refine ⟨(stock_count _).trans (by simpa [Certificate.pool] using S.bound),?_⟩
  apply stock_optimal _ _ _ _ _ adm
  · intro z hz _
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact S.tight i
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (S.positive i).le
  · intro e
    simpa [Certificate.pool,represented,List.map_ofFn,Fin.sum_ofFn,Function.comp_def] using S.capacity e

end Multiflow.DoubleClique.OptimalTightCone
