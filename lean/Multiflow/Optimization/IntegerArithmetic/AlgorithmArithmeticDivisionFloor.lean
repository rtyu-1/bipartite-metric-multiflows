import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivision
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Euclidean floor sums count bad multipliers in a binary search interval.
The recursion uses graph-bounded integer division and never enumerates the
possibly long interval defining its specification. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset

def floorTotal (n m a b : Nat) := ∑ i ∈ range n,(a*i+b)/m

private theorem layers {c n : Nat} (h : c≤n) :
    (∑ j ∈ range n, if j<c then (1:Nat) else 0)=c := by
  have eq : (range n).filter (·<c)=range c := by ext j;simp;omega
  rw [← Finset.sum_filter,eq];simp

private theorem dual_rows (n m a b : Nat) (hm : 0<m) (ha : 0<a) (hb : b<m) :
    floorTotal n m a b = floorTotal ((a*n+b)/m) a m ((a*n+b)%m) := by
  let t:Nat := (a*n+b)/m
  let r:Nat := (a*n+b)%m
  have total : m*t+r=a*n+b := Nat.div_add_mod _ _
  let f := fun i j => if j<(a*i+b)/m then 1 else 0
  let g := fun j i => if i<(m*j+r)/a then 1 else 0
  have s (i : Nat) (hi : i ∈ range n) : (a*i+b)/m≤t := by
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (mem_range.mp hi).le) b)
  have u (j : Nat) (hj : j ∈ range t) : (m*j+r)/a≤n := by
    have h := Nat.mul_le_mul_left m (show j+1≤t from mem_range.mp hj)
    rw [Nat.mul_add,Nat.mul_one] at h
    have sm : m*j+r<n*a := by rw [Nat.mul_comm n a];omega
    exact (Nat.div_lt_iff_lt_mul ha).mpr sm |>.le
  have fcount : floorTotal n m a b=∑ i ∈ range n,∑ j ∈ range t,f i j := by
    apply sum_congr rfl;intro i hi;exact (layers (s i hi)).symm
  have gcount : floorTotal t a m r=∑ j ∈ range t,∑ i ∈ range n,g j i := by
    apply sum_congr rfl;intro j hj;exact (layers (u j hj)).symm
  have reflect (i j : Nat) (hi : i<n) (hj : j<t) : f (n-1-i) j=g (t-1-j) i := by
    have ax := congrArg (a*·) (show (n-1-i)+(i+1)=n by omega)
    have mx := congrArg (m*·) (show (t-1-j)+(j+1)=t by omega)
    simp only [Nat.mul_add,Nat.mul_one] at ax mx
    have eq : j<(a*(n-1-i)+b)/m ↔ i<(m*(t-1-j)+r)/a := by
      rw [←Nat.succ_le_iff,←Nat.succ_le_iff,Nat.le_div_iff_mul_le hm,Nat.le_div_iff_mul_le ha]
      rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_comm j m,Nat.mul_comm i a]
      omega
    simp only [f,g,eq]
  calc
    floorTotal n m a b = ∑ i ∈ range n,∑ j ∈ range t,f i j := fcount
    _ = ∑ i ∈ range n,∑ j ∈ range t,f (n-1-i) j := (sum_range_reflect _ _).symm
    _ = ∑ i ∈ range n,∑ j ∈ range t,g (t-1-j) i := by
      apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
      exact reflect i j (mem_range.mp hi) (mem_range.mp hj)
    _ = ∑ j ∈ range t,∑ i ∈ range n,g (t-1-j) i := sum_comm
    _ = ∑ j ∈ range t,∑ i ∈ range n,g j i := sum_range_reflect (fun j=>∑ i ∈ range n,g j i) t
    _ = floorTotal t a m r := gcount.symm

private theorem normalize (n m a b : Nat) (hm : 0<m) :
    floorTotal n m a b=(a/m)*(n*(n-1)/2)+(b/m)*n+floorTotal n m (a%m) (b%m) := by
  have atIndex (i : Nat) : (a*i+b)/m=(a/m)*i+(b/m)+((a%m)*i+b%m)/m := by
    have h : a*i+b = m*((a/m)*i+b/m)+(a%m*i+b%m) := by
      calc
        a*i+b = (m*(a/m)+a%m)*i+(m*(b/m)+b%m) := by rw [Nat.div_add_mod,Nat.div_add_mod]
        _ = _ := by ring
    rw [h,Nat.mul_add_div hm]
  unfold floorTotal
  simp_rw [atIndex]
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum]
  simp [Finset.sum_range_id,Nat.mul_comm n (b/m)]

structure FloorFrame where
  slope : Nat
  height : Nat
  intercept : Nat
  constant : Nat
  work : Nat

def frame (n m a b : Nat) : FloorFrame :=
  let x := natural a m
  let z := natural b m
  let tri := natural (n*(n-1)) 2
  let next := natural (x.rem*n+z.rem) m
  ⟨x.rem,next.quot,next.rem,x.quot*tri.quot+z.quot*n,
    x.work+z.work+tri.work+next.work+7⟩

private theorem slope_eq (n m a b : Nat) : (frame n m a b).slope=a%m := (natural_spec ..).2
private theorem height_eq (n m a b : Nat) : (frame n m a b).height=(a%m*n+b%m)/m := by
  simp only [frame,(natural_spec ..).1,(natural_spec ..).2]
private theorem intercept_eq (n m a b : Nat) : (frame n m a b).intercept=(a%m*n+b%m)%m := by
  simp only [frame,(natural_spec ..).2]
private theorem constant_eq (n m a b : Nat) :
    (frame n m a b).constant=(a/m)*(n*(n-1)/2)+(b/m)*n := by
  simp only [frame,(natural_spec ..).1]

private theorem slope_pos {n m a b : Nat} (hm : 0<m) (next : (frame n m a b).height≠0) :
    0<(frame n m a b).slope := by
  rw [height_eq] at next
  rw [slope_eq]
  by_contra! no
  have z : a%m=0 := by omega
  simp only [z,zero_mul,zero_add,Nat.div_eq_of_lt (Nat.mod_lt b hm)] at next
  exact next rfl

structure FloorAnswer where
  value : Nat
  work : Nat
  calls : Nat

/-- Compute a floor sum without visiting its n summands. The modulus of a
recursive call is the previous slope reduced modulo the current modulus. -/
def floorSum (n m a b : Nat) (hm : 0<m) : FloorAnswer :=
  let s := frame n m a b
  if high : s.height=0 then ⟨s.constant,s.work+1,1⟩ else
    let t := floorSum s.height s.slope m s.intercept (slope_pos hm high)
    ⟨s.constant+t.value,s.work+2+t.work,1+t.calls⟩
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

theorem floorSum_correct (n m a b : Nat) (hm : 0<m) :
    (floorSum n m a b hm).value=floorTotal n m a b := by
  rw [floorSum]
  dsimp only
  split
  · rename_i z
    dsimp only
    rw [height_eq] at z
    have zt : a%m*n + b%m < m := (Nat.div_eq_zero_iff.mp z).resolve_left (by omega)
    have zero : floorTotal n m (a%m) (b%m)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact Nat.div_eq_of_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (mem_range.mp hi).le) _).trans_lt zt)
    rw [constant_eq,normalize n m a b hm,zero,Nat.add_zero]
  · rename_i hh
    dsimp only
    have pos := slope_pos hm hh
    rw [floorSum_correct _ _ _ _ pos,constant_eq,normalize n m a b hm,height_eq,slope_eq,intercept_eq]
    rw [←dual_rows n m (a%m) (b%m) hm (by simpa [slope_eq] using pos) (Nat.mod_lt b hm)]
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

private theorem height_le (n m a b : Nat) (hm : 0<m) : (frame n m a b).height≤n := by
  rw [height_eq]
  have h := Nat.mul_le_mul_right n (Nat.mod_lt a hm).le
  have bnd := Nat.mod_lt b hm
  have hi : a%m*n+b%m<(n+1)*m := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n m];omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hi)

theorem euclid_half (m r : Nat) (hr : 0<r) (small : r<m) : 2*(m%r)<m := by
  have q : 1≤m/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using small.le)
  have lt := Nat.mod_lt m hr
  have decomp := Nat.div_add_mod m r
  have lower := Nat.mul_le_mul_left r q
  rw [Nat.mul_one] at lower
  omega

private theorem frame_work {n m a b K : Nat} (hm : 0<m) (hn : n<2^K) (hM : m<2^K)
    (ha : a<2^K) (hb : b<2^K) : (frame n m a b).work≤27+36*K := by
  let B := 2^K
  have Bp : 0<B := Nat.pow_pos (by decide)
  have two : 2^(2*K+1)=B*B*2 := by rw [show 2*K+1=K+K+1 by omega,pow_succ,pow_add]
  have tri : n*(n-1)<2^(2*K+1) := by
    rw [two]
    have h := Nat.mul_le_mul (show n≤B by omega) (show n-1≤B by omega)
    have := Nat.mul_pos Bp Bp
    omega
  have y : (natural a m).rem*n+(natural b m).rem<2^(2*K+1) := by
    rw [(natural_spec ..).2,(natural_spec ..).2,two]
    have am := Nat.mod_lt a hm
    have bm := Nat.mod_lt b hm
    have h := Nat.mul_le_mul (show a%m≤B by omega) (show n≤B by omega)
    have := Nat.le_mul_of_pos_right B Bp
    omega
  have A := natural_work_of_lt_pow a m K ha
  have C := natural_work_of_lt_pow b m K hb
  have T := natural_work_of_lt_pow _ 2 _ tri
  have Y := natural_work_of_lt_pow _ m _ y
  dsimp only [frame];omega

private theorem run_cost {n m a b K : Nat} (hm : 0<m) (hn : n<2^K) (hM : m<2^K)
    (ha : a<2^K) (hb : b<2^K) :
    (floorSum n m a b hm).work≤(29+36*K)*(floorSum n m a b hm).calls := by
  have step := frame_work hm hn hM ha hb
  rw [floorSum]
  dsimp only
  split
  · dsimp only;omega
  · rename_i hi
    dsimp only
    have pos := slope_pos hm hi
    have smaller := (slope_eq n m a b).trans_lt (Nat.mod_lt _ hm)
    have inte := (intercept_eq n m a b).trans_lt (Nat.mod_lt _ hm)
    have child := run_cost pos ((height_le n m a b hm).trans_lt hn) (smaller.trans hM) hM (inte.trans hM)
    rw [Nat.mul_add,Nat.mul_one]
    omega
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

private theorem depth {n m a b k l : Nat} (hm : 0<m) (M : m<2^k) (R : a%m<2^l) :
    (floorSum n m a b hm).calls ≤ k+l+1 := by
  rw [floorSum]
  dsimp only
  split
  · dsimp only;omega
  · rename_i h
    dsimp only
    have pos := slope_pos hm h
    have sm := (slope_eq n m a b).trans_lt (Nat.mod_lt _ hm)
    have half := euclid_half m _ pos sm
    have nz : 0<k := by
      by_contra! z
      have eq : k=0 := by omega
      rw [eq,pow_zero] at M
      omega
    have pw : 2^k=2^(k-1)*2 := by
      conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    rw [pw] at M
    have c := depth (n:=(frame n m a b).height) (a:=m) (b:=(frame n m a b).intercept) pos
      ((slope_eq n m a b).trans_lt R)
      (show m%(frame n m a b).slope < 2^(k-1) by omega)
    omega
termination_by m
decreasing_by exact (slope_eq ..).trans_lt (Nat.mod_lt _ hm)

/-- The input size bounds all recursive operands. Counting the statement's
defining summands individually would be exponential in K. Actual execution
uses at most 2K+1 frames and a quadratic number of scalar operations. -/
theorem floorSum_bounds {n m a b K : Nat} (hm : 0<m) (hn : n<2^K) (hM : m<2^K)
    (ha : a<2^K) (hb : b<2^K) :
    (floorSum n m a b hm).calls≤2*K+1 ∧ (floorSum n m a b hm).work≤(29+36*K)*(2*K+1) := by
  have c := depth (n:=n) (b:=b) hm hM ((Nat.mod_lt a hm).trans hM)
  have ub : (floorSum n m a b hm).calls≤2*K+1 := by omega
  exact ⟨ub,(run_cost hm hn hM ha hb).trans (Nat.mul_le_mul_left _ ub)⟩

end Multiflow.Algorithm.ArithmeticDivision
