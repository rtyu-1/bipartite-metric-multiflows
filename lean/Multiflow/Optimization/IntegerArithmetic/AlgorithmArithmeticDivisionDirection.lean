import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionOrder

/-! The physical numerator vector W uses the original determinant D, so
its entries feed directly into a pivot and rank-one residue update. -/
namespace Multiflow.Algorithm.ArithmeticDivision

structure ColumnDirection where
  order : Nat
  multiplier : Nat
  weights : List Nat
  work : Nat

def rawDirection {d : Nat} (hd : 0<d) (as : List Nat) (small : ∀a∈as,a<d)
    (live : ∃a∈as, a≠0) : ColumnDirection :=
  let s := reduceOrder d as
  let search := goodMultiplier s.modulus s.slopes (reduceOrder_spec hd as small live).2.2.2.1
  let w := as.map (fun a => natural (a*search.index) d)
  ⟨s.modulus,search.index,w.map Result.rem,
    s.work+search.work+(w.map Result.work).sum+as.length⟩

theorem rawDirection_exact {d : Nat} (hd : 0<d) (as : List Nat) (small : ∀a∈as,a<d)
    (live : ∃a∈as, a≠0) :
    let w := rawDirection hd as small live
    1≤w.multiplier ∧ w.multiplier<w.order ∧ w.order∣d ∧
      w.weights=as.map (fun a=>a*w.multiplier%d) ∧ (∃v∈w.weights,0<v) ∧
      ∀v∈w.weights,(4*as.length)*v+d≤(4*as.length)*d := by
  let s := reduceOrder d as
  obtain ⟨gp,eq,rows,q2,_,_⟩ := reduceOrder_spec hd as small live
  let t := (goodMultiplier s.modulus s.slopes q2).index
  have ⟨pos,lt,nonzero,shrink⟩ := raw_column_shrink hd as small live
  let w := rawDirection hd as small live
  have vals : w.weights=as.map (fun a=>a*t%d) := by
    dsimp only [w,rawDirection]
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    exact (natural_spec ..).2
  have expand (a : Nat) : s.scale*a*t%d=s.scale*(a*t%s.modulus) := by
    rw [Nat.mul_assoc,←eq,Nat.mul_mod_mul_left]
  have len : s.slopes.length=as.length := by
    simpa using congrArg List.length rows
  refine ⟨pos,lt,⟨s.scale,by rw [Nat.mul_comm];exact eq.symm⟩,vals,?_,?_⟩
  · rcases nonzero with ⟨a,ha,nz⟩
    refine ⟨s.scale*(a*t%s.modulus),?_,Nat.mul_pos gp (Nat.pos_of_ne_zero nz)⟩
    rw [vals,←rows]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,expand a⟩
  · intro v hv
    change v∈w.weights at hv
    rw [vals,←rows] at hv
    obtain ⟨_,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    rw [expand]
    have sub := Nat.mul_le_mul_left s.scale (shrink a ha)
    change s.scale*((4*s.slopes.length)*(a*t%s.modulus)+s.modulus)≤s.scale*((4*s.slopes.length)*s.modulus) at sub
    rw [len,Nat.mul_add,eq,Nat.mul_left_comm s.scale,Nat.mul_left_comm s.scale,eq] at sub
    exact sub

private theorem direction_cost {d t K : Nat} (as : List Nat) (small : ∀a∈as,a<2^K)
    (tt : t<2^K) :
    ((as.map (fun a=>natural (a*t) d)).map Result.work).sum ≤ as.length*(2+6*(K+K)) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have mul : a*t<2^(K+K) := by rw [pow_add];exact Nat.mul_lt_mul_of_lt_of_lt (small a (by simp)) tt
    have div := natural_work_of_lt_pow _ d _ mul
    have tail := ih (fun x hx => small x (by simp [hx]))
    rw [List.length_cons,Nat.succ_mul]
    simp only [List.map_cons,List.sum_cons]
    omega

/-- All charges for cyclic-order reduction, threshold calculation, search
and materializing W. For K-bit D this is O((p+1)(K+1)^3). -/
theorem rawDirection_work {d K : Nat} (hd : 0<d) (hm : d<2^K) (as : List Nat)
    (small : ∀a∈as,a<d) (live : ∃a∈as, a≠0) :
    let p := as.length
    (rawDirection hd as small live).work ≤
      (p*((1+K+K)*(4+6*K))+(1+p)*(2+6*K))+
      (6+6*K+K*(6+6*K+p*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5)))+
      p*(2+6*(K+K))+p := by
  let s := reduceOrder d as
  obtain ⟨gp,eq,rows,q2,inner,_⟩ := reduceOrder_spec hd as small live
  have len : s.slopes.length=as.length := by simpa using congrArg List.length rows
  have mod : s.modulus<2^K := (Nat.le_mul_of_pos_left _ gp).trans_lt (eq.trans_lt hm)
  let t := (goodMultiplier s.modulus s.slopes q2).index
  have found := goodMultiplier_correct s.modulus s.slopes q2
  have G := reduceOrder_work hd hm as small
  have F := (goodMultiplier_work q2 mod s.slopes (fun x hx => (inner x hx).trans mod)).2
  rw [len] at F
  have W := direction_cost (d:=d) as (fun x hx => (small x hx).trans hm)
    (show t<2^K from found.2.1.trans mod)
  change (reduceOrder d as).work+(goodMultiplier s.modulus s.slopes q2).work+
    ((as.map (fun a=>natural (a*t) d)).map Result.work).sum+as.length≤_
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add G F) W) _

end Multiflow.Algorithm.ArithmeticDivision
