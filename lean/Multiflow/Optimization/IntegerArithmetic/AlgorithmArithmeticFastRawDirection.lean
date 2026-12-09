import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionGCDLinear
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDirection

/-! Extract a physical pivot direction from a nonzero residue column. The
actual order reduction uses Euclid and the multiplier uses cached dyadic
blocks. The original common denominator is restored in all output coordinates. -/
namespace Multiflow.Algorithm.ArithmeticDivision.FastMultiplier
open private direction_cost from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDirection

private def slopeTable (xs : List ℕ) : Fin xs.length → ℕ :=
  let data := xs.toArray
  fun i => data[i.val]'(by simp [data])

@[simp] private theorem slope_get (xs : List ℕ) (i : Fin xs.length) : slopeTable xs i=xs.get i := by simp [slopeTable,List.get_eq_getElem]

private def select (s : OrderData) (hq : 2≤s.modulus) (small : ∀a∈s.slopes,a<s.modulus) :=
  run s.modulus hq (slopeTable s.slopes) (fun i => slope_get s.slopes i ▸ small _ (List.get_mem _ i))

def rawDirection {d : ℕ} (hd : 0<d) (as : List ℕ) (small : ∀a∈as,a<d) (live : ∃a∈as,a≠0) : ColumnDirection :=
  let s := reduceOrder d as
  have spec := reduceOrder_spec hd as small live
  let search := select s spec.2.2.2.1 spec.2.2.2.2.1
  let cells := as.map (fun a => natural (a*search.value) d)
  ⟨s.modulus,search.value,cells.map Result.rem,s.work+search.ops+(cells.map Result.work).sum+as.length⟩

private theorem select_spec (s : OrderData) (hq : 2≤s.modulus) (small : ∀a∈s.slopes,a<s.modulus) :
    let t := (select s hq small).value
    0<t ∧ t<s.modulus ∧ ∀a∈s.slopes, a*t%s.modulus<threshold s.modulus s.slopes.length := by
  let safe := fun i => (slope_get s.slopes i) ▸ small _ (List.get_mem _ i)
  obtain ⟨lo,hi,good⟩ := run_spec s.modulus hq (slopeTable s.slopes) safe
  refine ⟨lo,hi,?_⟩
  intro a ha
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp ha
  simpa only [select,slope_get,eq] using good i

theorem rawDirection_exact {d : ℕ} (hd : 0<d) (as : List ℕ) (small : ∀a∈as,a<d)
    (live : ∃a∈as,a≠0) :
    let w := rawDirection hd as small live
    1≤w.multiplier ∧ w.multiplier<w.order ∧ w.order∣d ∧
      w.weights=as.map (fun a=>a*w.multiplier%d) ∧ (∃v∈w.weights,0<v) ∧
      ∀v∈w.weights,(4*as.length)*v+d≤(4*as.length)*d := by
  let s := reduceOrder d as
  obtain ⟨gp,eq,rows,q2,inner,unit⟩ := reduceOrder_spec hd as small live
  let t := (select s q2 inner).value
  obtain ⟨pos,lt,bb⟩ := select_spec s q2 inner
  have len : s.slopes.length=as.length := by simpa using congrArg List.length rows
  have p : 0<s.slopes.length := by obtain ⟨a,ha,_⟩ := live; rw [len]; exact List.length_pos_of_mem ha
  have nonzero : ∃a∈s.slopes,a*t%s.modulus≠0 := by
    by_contra! bad
    have bound : s.modulus ≤ t := Nat.le_of_dvd pos (unit_column_order unit t bad)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt bound)
  have shrink (a) (ha : a∈s.slopes) : (4*s.slopes.length)*(a*t%s.modulus)+s.modulus≤(4*s.slopes.length)*s.modulus :=
    (threshold_iff (by omega : 0<s.modulus) p (Nat.mod_lt _ (by omega))).mp (bb a ha)
  let w := rawDirection hd as small live
  have vals : w.weights=as.map (fun a=>a*t%d) := by
    dsimp only [w,rawDirection]; rw [List.map_map]; apply List.map_congr_left; intro a _; exact (natural_spec ..).2
  have expand (a : ℕ) : s.scale*a*t%d=s.scale*(a*t%s.modulus) := by rw [Nat.mul_assoc,←eq,Nat.mul_mod_mul_left]
  refine ⟨pos,lt,⟨s.scale,by rw [Nat.mul_comm];exact eq.symm⟩,vals,?_,?_⟩
  · obtain ⟨a,ha,nz⟩ := nonzero
    refine ⟨s.scale*(a*t%s.modulus),?_,Nat.mul_pos gp (Nat.pos_of_ne_zero nz)⟩
    rw [vals,←rows]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,expand a⟩
  · intro v hv
    rw [vals,←rows] at hv
    obtain ⟨_,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    rw [expand]
    have h := Nat.mul_le_mul_left s.scale (shrink a ha)
    change s.scale*(4*s.slopes.length*(a*t%s.modulus)+s.modulus) ≤ s.scale*(4*s.slopes.length*s.modulus) at h
    rw [len,Nat.mul_add,eq,Nat.mul_left_comm s.scale,Nat.mul_left_comm s.scale,eq] at h
    exact h

theorem rawDirection_work {d K : ℕ} (hd : 0<d) (bits : d<2^K) (as : List ℕ)
    (small : ∀a∈as,a<d) (live : ∃a∈as,a≠0) :
    (rawDirection hd as small live).work ≤ 20200*(as.length+1)*(K+1)*(1+Nat.clog 2 (3*precision as.length K))^2 := by
  let s := reduceOrder d as
  obtain ⟨gp,eq,rows,q2,inner,_⟩ := reduceOrder_spec hd as small live
  let t := (select s q2 inner).value
  have mod : s.modulus<2^K := (Nat.le_mul_of_pos_left _ gp).trans_lt (eq.trans_lt bits)
  have len : s.slopes.length=as.length := by simpa using congrArg List.length rows
  let L := (1+Nat.clog 2 (3*precision as.length K))^2
  have hL : 1≤L := Nat.one_le_pow _ _ (by omega)
  have sel := run_work_of_lt_pow s.modulus q2 (slopeTable s.slopes)
    (fun i => (slope_get _ i) ▸ inner _ (List.get_mem _ i)) K mod
  change (select s q2 inner).ops ≤ 20100*(K+1)*(s.slopes.length+1)*(1+Nat.clog 2 (3*precision s.slopes.length K))^2 at sel
  rw [len] at sel
  have paid : (select s q2 inner).ops ≤ 20100*(K+1)*(as.length+1)*L := sel
  have cg := reduceOrder_linear hd bits as (fun a ha => (small a ha).trans bits)
  have w := direction_cost (d:=d) as (fun a ha => (small a ha).trans bits) (((select_spec s q2 inner).2.1.trans mod) : t<2^K)
  change (reduceOrder d as).work+(select s q2 inner).ops+((as.map (fun a=>natural (a*t) d)).map Result.work).sum+as.length ≤ 20200*(as.length+1)*(K+1)*L
  have factor := Nat.mul_le_mul_left ((as.length+1)*(K+1)) hL
  nlinarith only [factor,cg,paid,w,Nat.zero_le as.length,Nat.zero_le K,Nat.zero_le (as.length*K)]

end Multiflow.Algorithm.ArithmeticDivision.FastMultiplier
