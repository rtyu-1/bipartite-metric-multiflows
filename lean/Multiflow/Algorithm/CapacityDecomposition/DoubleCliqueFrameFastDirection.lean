import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConeDirection
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastRawDirection

/-! Create a shrinking direction for an integer frame from stored
residues. The multiplier search, order reduction and all output
coordinates are charged to the same returned direction. -/
namespace Multiflow.Algorithm.ArithmeticCone
open ArithmeticDivision
variable {p : ℕ}

def fastDirectionBudget (p K : ℕ) :=
  p*p+20200*(p+1)*(K+1)*(1+Nat.clog 2 (3*FastMultiplier.precision p K))^2+2*p

/-- Scan the stored residue table once and keep the complete weight vector
in an array for subsequent ray and ratio queries. -/
def Frame.fastDirection (f : Frame p) (large : 1<f.d) : Direction f (fastDirectionBudget p) := by
  let col := f.column large
  let a := fun i => (f.R i col.val).toNat
  have nn (i) : 0≤f.R i col.val := by rw [f.residue];exact Int.emod_nonneg _ (by exact_mod_cast f.positive.ne')
  have small (i) : a i<f.d := by
    have := Int.emod_lt_of_pos (f.Z i col.val) (show (0:ℤ)<f.d by exact_mod_cast f.positive)
    rw [←f.residue] at this
    dsimp [a];omega
  let as := List.ofFn a
  have hsmall : ∀ x∈as,x<f.d := by
    simpa only [as,List.mem_ofFn,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff] using small
  have alive : ∃ x∈as,x≠0 := by
    obtain ⟨i,h⟩ := col.property
    refine ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    have := nn i
    dsimp [a];omega
  let out := FastMultiplier.rawDirection f.positive as hsmall alive
  obtain ⟨_,_,_,wts,yes,cut⟩ := FastMultiplier.rawDirection_exact f.positive as hsmall alive
  change out.weights=_ at wts
  have len : out.weights.length=p := by simp [wts,as]
  let table := out.weights.toArray
  let W := fun i : Fin p => table[i.val]'(by dsimp [table];simpa only [List.size_toArray,len] using i.isLt)
  have read (i : Fin p) : W i=out.weights[i.val]'(len.symm ▸ i.isLt) := by simp [W,table]
  have vals (i) : W i=a i*out.multiplier%f.d := by simp [read,wts,as,out]
  refine ⟨col.val,out.multiplier,W,?_,?_,?_,col.work+out.work+2*p,?_⟩
  · obtain ⟨v,mem,hv⟩ := yes
    change v∈out.weights at mem
    obtain ⟨i,hi,iv⟩ := List.mem_iff_getElem.mp mem
    refine ⟨⟨i,len ▸ hi⟩,?_⟩
    rw [read];exact iv.symm ▸ hv
  · intro i
    rw [read]
    simpa only [as,List.length_ofFn] using cut _ (List.getElem_mem ..)
  · intro i
    rw [vals,Int.natCast_mod,Int.natCast_mul,Int.toNat_of_nonneg (nn i),f.residue]
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]
  · intro K hk
    apply Nat.add_le_add_right (Nat.add_le_add col.bound _) _
    simpa only [as,List.length_ofFn] using FastMultiplier.rawDirection_work f.positive hk as hsmall alive

theorem Frame.fastDirection_work (f : Frame p) (large : 1<f.d) (K : ℕ) (bits : f.d<2^K) :
    (f.fastDirection large).work ≤
      p*p+20200*(p+1)*(K+1)*(1+Nat.clog 2 (3*FastMultiplier.precision p K))^2+2*p :=
  (f.fastDirection large).budget K bits

end Multiflow.Algorithm.ArithmeticCone
