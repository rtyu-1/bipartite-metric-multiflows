import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-! The search directions of exact rational conjugate gradients build a
strictly increasing subspace until the system residual vanishes. -/
namespace Multiflow.AlgorithmArithmeticCG

open Submodule
variable {d : Nat}
abbrev Operator (d : Nat) := Space d →ₗ[ℚ] Space d

structure SPD (A : Operator d) : Prop where
  symmetric : ∀ x y, dotProduct (A x) y = dotProduct x (A y)
  positive : ∀ x, x≠0 → 0<dotProduct x (A x)

theorem norm_zero (r : Space d) : dotProduct r r=0 ↔ r=0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (r i)).trans <| by
    simp [funext_iff]

def grow (U : Submodule ℚ (Space d)) (p : Space d) := U ⊔ Submodule.span ℚ {p}

theorem grow_old (U : Submodule ℚ (Space d)) (p : Space d) : U ≤ grow U p := le_sup_left
theorem grow_new (U : Submodule ℚ (Space d)) (p : Space d) : p ∈ grow U p :=
  (show Submodule.span ℚ {p} ≤ grow U p from le_sup_right) (Submodule.mem_span_singleton_self p)

private theorem grow_decomp {U : Submodule ℚ (Space d)} {p v : Space d} (hv : v ∈ grow U p) :
    ∃ u∈U,∃ a : ℚ,v = u+a • p := by
  rcases Submodule.mem_sup.mp hv with ⟨u,hu,w,hw,eq⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨u,hu,a,eq.symm⟩

private theorem extend_zero {U : Submodule ℚ (Space d)} {p z : Space d}
    (u : ∀ y∈U,dotProduct z y=0) (s : dotProduct z p=0) (y) (hy : y ∈ grow U p) : dotProduct z y=0 := by
  obtain ⟨w,hw,a,rfl⟩ := grow_decomp hy
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at *
  simp [u w hw,s]

/-- The Krylov flag is ghost data. It does not appear in the executable state. -/
structure Flag (A : Operator d) (U : Submodule ℚ (Space d)) (r p : Space d) : Prop where
  orth : ∀ v∈U,dotProduct r v=0
  conjugate : ∀ v∈U,dotProduct (A p) v=0
  direction : p-r∈U
  image : ∀ v∈U,A v ∈ grow U p

theorem Flag.start (A : Operator d) (r : Space d) : Flag A ⊥ r r := by
  constructor
  · intro v hv;simpa using congrArg (dotProduct r) (by simpa using hv : v=0)
  · intro v hv;simpa using congrArg (dotProduct (A r)) (by simpa using hv : v=0)
  · simp
  · intro v hv;rw [show v=0 by simpa using hv,map_zero];exact zero_mem _

def alpha (A : Operator d) (r p : Space d) := dotProduct r r / dotProduct p (A p)
def afterR (A : Operator d) (r p : Space d) := r - alpha A r p • A p
def beta (A : Operator d) (r p : Space d) := dotProduct (afterR A r p) (afterR A r p) / dotProduct r r
def afterP (A : Operator d) (r p : Space d) := afterR A r p + beta A r p • p

private theorem Flag.rp {A : Operator d} {U : Submodule ℚ (Space d)} {r p : Space d}
    (F : Flag A U r p) : dotProduct r p = dotProduct r r := by
  have v := F.orth _ F.direction
  simpa only [dotProduct_sub,sub_eq_zero] using v

private theorem Flag.outside {A : Operator d} {U : Submodule ℚ (Space d)} {r p : Space d}
    (F : Flag A U r p) (live : dotProduct r r ≠ 0) : p ∉ U :=
  fun inside => live (F.rp ▸ F.orth _ inside)

theorem Flag.dimension_grows {A : Operator d} {U : Submodule ℚ (Space d)} {r p : Space d}
    (F : Flag A U r p) (live : dotProduct r r ≠ 0) :
    Module.finrank ℚ U < Module.finrank ℚ (grow U p) := by
  by_contra! no
  have eq := Submodule.eq_of_le_of_finrank_le (grow_old U p) no
  exact F.outside live (eq ▸ grow_new U p)

theorem Flag.next {A : Operator d} (H : SPD A) {U : Submodule ℚ (Space d)} {r p : Space d}
    (F : Flag A U r p) (live : dotProduct r r ≠ 0) :
    Flag A (grow U p) (afterR A r p) (afterP A r p) := by
  let W := grow U p
  have hpW : p∈W := grow_new U p
  have hrW : r∈W := by
    have h := W.sub_mem hpW (grow_old U p F.direction)
    simpa using h
  have nzp : p≠0 := fun z=>F.outside live (z ▸ U.zero_mem)
  have den : dotProduct p (A p) ≠ 0 := (H.positive p nzp).ne'
  have ascale : alpha A r p * dotProduct p (A p) = dotProduct r r := by
    exact div_mul_cancel₀ _ den
  have a0 : alpha A r p ≠ 0 := div_ne_zero live den
  have bscale : beta A r p * dotProduct r r = dotProduct (afterR A r p) (afterR A r p) :=
    div_mul_cancel₀ _ live
  have rnU (v) (hv : v∈U) : dotProduct (afterR A r p) v=0 := by
    change dotProduct (r-alpha A r p • A p) v=0
    rw [sub_dotProduct,smul_dotProduct,F.orth v hv,F.conjugate v hv,smul_zero,sub_zero]
  have rp : dotProduct (afterR A r p) p=0 := by
    change dotProduct (r-alpha A r p • A p) p=0
    rw [sub_dotProduct,smul_dotProduct,F.rp,dotProduct_comm (A p) p,smul_eq_mul,ascale,sub_self]
  have rnW := extend_zero rnU rp
  have norm : dotProduct (afterR A r p) (afterR A r p) =
      -(alpha A r p * dotProduct (afterR A r p) (A p)) := by
    change dotProduct (afterR A r p) (r-alpha A r p • A p)=_
    rw [dotProduct_sub,dotProduct_smul,rnW r hrW,smul_eq_mul,zero_sub]
  have pp : dotProduct (A (afterP A r p)) p=0 := by
    rw [H.symmetric]
    change dotProduct (afterR A r p + beta A r p • p) (A p)=0
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    change dotProduct (afterR A r p) (A p) + beta A r p * dotProduct p (A p) = 0
    apply (mul_left_cancel₀ a0)
    calc
      alpha A r p * (dotProduct (afterR A r p) (A p) + beta A r p * dotProduct p (A p)) =
          alpha A r p * dotProduct (afterR A r p) (A p) + beta A r p * (alpha A r p * dotProduct p (A p)) := by ring
      _ = alpha A r p * 0 := by rw [ascale,bscale,norm];ring
  have pnU (v) (hv : v∈U) : dotProduct (A (afterP A r p)) v=0 := by
    rw [H.symmetric]
    change dotProduct (afterR A r p + beta A r p • p) (A v)=0
    rw [add_dotProduct,smul_dotProduct,rnW _ (F.image _ hv),←H.symmetric,F.conjugate _ hv,smul_zero,add_zero]
  let W' := grow W (afterP A r p)
  have rnW' : afterR A r p∈W' := by
    have h := W'.sub_mem (grow_new W (afterP A r p)) (W'.smul_mem (beta A r p) (grow_old W _ hpW))
    simpa only [afterP,add_sub_cancel_right] using h
  have term : alpha A r p • A p ∈ W' := by
    have h := W'.sub_mem (grow_old W _ hrW) rnW'
    simpa only [afterR,sub_sub_cancel] using h
  have apW' : A p∈W' := by
    have h := W'.smul_mem (alpha A r p)⁻¹ term
    simpa only [smul_smul,inv_mul_cancel₀ a0,one_smul] using h
  refine ⟨rnW,extend_zero pnU pp,?_,?_⟩
  · simpa only [afterP,add_sub_cancel_left] using W.smul_mem (beta A r p) hpW
  · intro v hv
    obtain ⟨u,hu,t,rfl⟩ := grow_decomp hv
    rw [map_add,map_smul]
    exact W'.add_mem (grow_old W _ (F.image _ hu)) (W'.smul_mem t apW')

end Multiflow.AlgorithmArithmeticCG
