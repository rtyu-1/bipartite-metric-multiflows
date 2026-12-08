import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeScans
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDirection
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionTable

namespace Multiflow.Algorithm.ArithmeticCone
open Matrix ArithmeticDivision
variable {p : Nat}

/-- Integral generator columns, stored scaled inverse and its canonical
residue table. The orientation sign stays fixed throughout refinement. -/
structure Frame (p : Nat) where
  A : Mat p
  Z : Mat p
  R : Mat p
  d : Nat
  positive : 0<d
  s : ℤ
  unit : s*s=1
  determinant : s*A.det=(d:ℤ)
  left : Z*A=(d:ℤ) • 1
  right : A*Z=(d:ℤ) • 1
  residue : ∀ i j,R i j=Z i j%(d:ℤ)

theorem Frame.modulus_abs (f : Frame p) : f.A.det.natAbs=f.d := by
  have unit := congrArg Int.natAbs f.unit
  simp only [Int.natAbs_mul,Int.natAbs_one] at unit
  have one : f.s.natAbs=1 := Nat.eq_one_of_mul_eq_one_right unit
  simpa [Int.natAbs_mul,one] using congrArg Int.natAbs f.determinant

theorem Frame.live (f : Frame p) (large : 1<f.d) : ∃ j i, f.R i j≠0 := by
  by_contra! empty
  let K : Mat p := Matrix.of fun i j=>f.Z i j/(f.d:ℤ)
  have eqn : f.Z=(f.d:ℤ) • K := by
    ext i j
    have z := (f.residue i j).symm.trans (empty j i)
    simpa [K,z] using (Int.emod_add_ediv (f.Z i j) (f.d:ℤ)).symm
  have eq := f.right
  rw [eqn,Matrix.mul_smul] at eq
  have inv : f.A*K=1 := by
    ext i j
    have h := congrFun (congrFun eq i) j
    change (f.d:ℤ)*(f.A*K) i j=(f.d:ℤ)*(1:Mat p) i j at h
    exact mul_left_cancel₀ (by exact_mod_cast f.positive.ne') h
  have det := congrArg (fun A : Mat p=>A.det.natAbs) inv
  simp [Matrix.det_mul,Int.natAbs_mul,f.modulus_abs] at det
  omega

def Frame.column (f : Frame p) (large : 1<f.d) : LiveColumn f.R :=
  scanColumn f.R (f.live large)

def rawBudget (p K : Nat) :=
  (p*((1+K+K)*(4+6*K))+(1+p)*(2+6*K))+
  (6+6*K+K*(6+6*K+p*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5)))+
  p*(2+6*(K+K))+p

def directionBudget (p K : Nat) := p*p+rawBudget p K

structure Direction (f : Frame p) (budgetAt : Nat → Nat := directionBudget p) where
  column : Fin p
  multiplier : Nat
  W : Fin p → Nat
  live : ∃ i,0<W i
  shrink : ∀ i,4*p*W i+f.d≤4*p*f.d
  mod_eq : ∀ i,(W i:ℤ)=(f.Z i column*multiplier)%(f.d:ℤ)
  work : Nat
  budget : ∀ K,f.d<2^K → work ≤ budgetAt K

def makeDirection (f : Frame p) (large : 1<f.d) : Direction f := by
  let col := f.column large
  let a := fun i=> (f.R i col.val).toNat
  have nn (i) : 0≤f.R i col.val := by rw [f.residue];exact Int.emod_nonneg _ (by exact_mod_cast f.positive.ne')
  have small (i) : a i<f.d := by
    have := Int.emod_lt_of_pos (f.Z i col.val) (show (0:ℤ)<f.d by exact_mod_cast f.positive)
    rw [←f.residue] at this
    dsimp [a];omega
  let as := List.ofFn a
  have hsmall : ∀x∈as,x<f.d := by simpa only [as,List.mem_ofFn,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff] using small
  have alive : ∃x∈as,x≠0 := by
    obtain ⟨i,h⟩ := col.property
    refine ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    have := nn i
    dsimp [a];omega
  let out := rawDirection f.positive as hsmall alive
  obtain ⟨_,_,_,wts,yes,cut⟩ := rawDirection_exact f.positive as hsmall alive
  change out.weights=_ at wts
  have len : out.weights.length=p := by simp [wts,as]
  let W := fun i : Fin p=>out.weights[i.val]'(len.symm ▸ i.isLt)
  have vals (i) : W i=a i*out.multiplier%f.d := by simp [W,wts,as,out]
  refine ⟨col.val,out.multiplier,W,?_,?_,?_,col.work+out.work,?_⟩
  · obtain ⟨v,mem,hv⟩ := yes
    change v∈out.weights at mem
    obtain ⟨i,hi,iv⟩ := List.mem_iff_getElem.mp mem
    refine ⟨⟨i,len ▸ hi⟩,?_⟩
    change 0<out.weights[i]
    exact iv.symm ▸ hv
  · intro i
    simpa only [as,List.length_ofFn] using cut (W i) (List.getElem_mem ..)
  · intro i
    rw [vals,Int.natCast_mod,Int.natCast_mul,Int.toNat_of_nonneg (nn i),f.residue]
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]

  · intro K hk
    apply Nat.add_le_add col.bound
    simpa only [rawBudget,as,List.length_ofFn] using rawDirection_work f.positive hk as hsmall alive

/-- Produce the integer ray from graph-bounded columns and a canonical
residue direction. No division on a target coordinate occurs. -/
def newRay (f : Frame p) {budgetAt : Nat → Nat} (w : Direction f budgetAt) (i : Fin p) : ℤ :=
  (signed (∑ j,f.A i j*(w.W j:ℤ)) f.d).quot

theorem newRay_eq (f : Frame p) {budgetAt : Nat → Nat} (w : Direction f budgetAt) (i : Fin p) :
    (f.d:ℤ)*newRay f w i = ∑ j,f.A i j*(w.W j:ℤ) := by
  let t : ℤ := w.multiplier
  let Q := fun j=>f.Z j w.column*t/(f.d:ℤ)
  have val (j) : (w.W j:ℤ)=f.Z j w.column*t-(f.d:ℤ)*Q j := by
    have h := Int.emod_add_ediv (f.Z j w.column*t) (f.d:ℤ)
    have eq := w.mod_eq j
    change _=(f.Z j w.column*t)%_ at eq
    dsimp only [Q];omega
  have dot := congrFun (congrFun f.right i) w.column
  change ∑ j,f.A i j*f.Z j w.column=(f.d:ℤ)*(1:Mat p) i w.column at dot
  have expr : (∑ j,f.A i j*(w.W j:ℤ)) =
      (f.d:ℤ)*((1:Mat p) i w.column*t-∑ j,f.A i j*Q j) := by
    simp_rw [val]
    calc
      _ = (∑ j,f.A i j*f.Z j w.column)*t - (f.d:ℤ)*∑ j,f.A i j*Q j := by
        rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _;ring
      _ = _ := by rw [dot];ring
  unfold newRay
  rw [(signed_spec ..).1,expr,Int.mul_ediv_cancel_left _ (by exact_mod_cast f.positive.ne')]

end Multiflow.Algorithm.ArithmeticCone
