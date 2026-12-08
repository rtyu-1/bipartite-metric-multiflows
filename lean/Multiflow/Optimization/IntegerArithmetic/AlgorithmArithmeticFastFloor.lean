import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox

/-! A Euclidean floor-sum state carries the quotient and remainder of
`a*n+b` from its dyadic input block. Every reciprocal step recovers the
next height by subtraction of three short Euclidean quotients. -/
namespace Multiflow.Algorithm.ArithmeticDivision.FastFloor
open Finset
open private smooth smooth_error triangular from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox
open private dual_rows normalize from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloor

structure State where
  n : ℕ
  M : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  r : ℕ
  slope : a < M
  intercept : b < M
  residue : r < M
  equation : a*n+b=M*q+r

namespace State
variable (s : State)

theorem mpos : 0<s.M := Nat.zero_lt_of_lt s.slope

theorem qspec : (s.a*s.n+s.b)/s.M=s.q := by simp [s.equation,Nat.mul_add_div s.mpos,Nat.div_eq_of_lt s.residue]
theorem rspec : (s.a*s.n+s.b)%s.M=s.r := by simp [s.equation,Nat.mod_eq_of_lt s.residue]

theorem apos (live : 0<s.q) : 0<s.a := by
  by_contra! z
  have eq := s.equation
  have lim := s.intercept
  have le := Nat.le_mul_of_pos_right s.M live
  simp [show s.a=0 by omega] at eq
  omega

theorem smaller : s.q ≤ s.n := by
  rw [←s.qspec]
  have hi := Nat.mul_le_mul_right s.n s.slope.le
  have bd := s.intercept
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul s.mpos,Nat.succ_mul,Nat.mul_comm s.n s.M]
  omega

theorem reciprocal (live : 0<s.q) : floorTotal s.n s.M s.a s.b = floorTotal s.q s.a s.M s.r := by
  simpa only [s.qspec,s.rspec] using dual_rows s.n s.M s.a s.b s.mpos (s.apos live) s.intercept

/-- The quotient is derived from a signed difference. The residue is the
third short division's remainder. Neither uses division of a long height. -/
private theorem next_eq {v w j : Result ℕ}
    (hv : v.rem+s.a*v.quot=s.M) (hw : w.rem+s.a*w.quot=s.r) (hj : j.rem+s.a*j.quot=s.b)
    (rem : j.rem<s.a) :
    v.rem*s.q+w.rem=s.a*((s.n+j.quot)-(v.quot*s.q+w.quot))+j.rem := by
  have eq := s.equation
  have times := congrArg (· * s.q) hv
  have sum : s.a*(s.n+j.quot)+j.rem=s.a*(v.quot*s.q+w.quot)+(v.rem*s.q+w.rem) := by
    nlinarith only [eq,hj,hw,times]
  have le : v.quot*s.q+w.quot ≤ s.n+j.quot := by
    by_contra! bad
    have lower := Nat.mul_le_mul_left s.a (show s.n+j.quot+1≤v.quot*s.q+w.quot from bad)
    rw [Nat.mul_add,Nat.mul_one] at lower
    omega
  have cancel := congrArg (s.a*·) (Nat.sub_add_cancel le)
  dsimp only at cancel
  rw [Nat.mul_add] at cancel
  omega

structure Move where
  child : State
  constant : ℚ
  ops : ℕ
  short : child.M=s.a ∧ child.n=s.q ∧ child.a=s.M%s.a
  law : (floorTotal s.q s.a s.M s.r:ℚ) = constant + (floorTotal child.n child.M child.a child.b:ℚ)

def advance (live : 0<s.q) : s.Move := by
  have ha := s.apos live
  let v := positive s.M s.a ha
  let w := positive s.r s.a ha
  let j := positive s.b s.a ha
  have vs := positive_spec s.M s.a ha
  have ws := positive_spec s.r s.a ha
  have js := positive_spec s.b s.a ha
  let q := (s.n+j.quot)-(v.quot*s.q+w.quot)
  let c : State := ⟨s.q,s.a,v.rem,w.rem,q,j.rem,vs.2,ws.2,js.2,s.next_eq vs.1 ws.1 js.1 js.2⟩
  let constant : ℚ := (v.quot:ℚ)*s.q*(s.q-1:ℕ)/2 + (w.quot:ℚ)*s.q
  have natural_eq (x : ℕ) : natural x s.a = {positive x s.a ha with work := (positive x s.a ha).work+1} := by simp [natural,ha]
  have get (x : ℕ) : (positive x s.a ha).quot=x/s.a ∧ (positive x s.a ha).rem=x%s.a := by simpa only [natural_eq] using natural_spec x s.a
  refine ⟨c,constant,v.work+w.work+j.work+11,⟨rfl,rfl,(get _).2⟩,?_⟩
  rw [normalize s.q s.a s.M s.r ha]
  simp only [Nat.cast_add,Nat.cast_mul,c,v,w,constant,(get _).1,(get _).2]
  congr 2
  have t : ((s.q*(s.q-1)/2:ℕ):ℚ) = (s.q:ℚ)*(s.q-1:ℕ)/2 := by rw [←sum_range_id, Nat.cast_sum,triangular]
  rw [t]; ring

private theorem quotient_short (N E : ℕ) (input : s.n≤N) (close : N<s.q*E) (many : 2≤s.q) :
    s.M < (2*E)*s.a := by
  have pos := s.apos (by omega)
  have dec := congrArg (s.M*·) (show s.q-1+1=s.q by omega)
  dsimp only at dec
  rw [Nat.mul_add,Nat.mul_one] at dec
  have eq := s.equation
  have lim := s.intercept
  have low : s.M*(s.q-1)<s.a*s.n := by omega
  by_contra! bad
  have comp := Nat.mul_le_mul_right (s.q-1) bad
  have dbl := Nat.mul_le_mul_left (E*s.a) (show s.q≤2*(s.q-1) by omega)
  have strict := Nat.mul_lt_mul_of_pos_left (input.trans_lt close) pos
  nlinarith only [low,comp,dbl,strict]

theorem advance_work (N E k : ℕ) (input : s.n≤N) (close : N<s.q*E) (many : 2≤s.q)
    (bits : 2*E≤2^k) : (s.advance (by omega)).ops ≤ 14+18*k := by
  have ha := s.apos (by omega : 0<s.q)
  have bound := (s.quotient_short N E input close many).trans_le (Nat.mul_le_mul_right s.a bits)
  have v := positive_work k s.M s.a ha bound
  have w := positive_work k s.r s.a ha (s.residue.trans bound)
  have j := positive_work k s.b s.a ha (s.intercept.trans bound)
  change (positive s.M s.a ha).work+(positive s.r s.a ha).work+(positive s.b s.a ha).work+11 ≤ _
  omega

/-- Any two consecutive nonzero reductions halve the summation length up
to an additive constant, independently of the modulus and intercept. -/
theorem two_heights (live : 0<s.q) :
    let t := (s.advance live).child
    2*t.q < s.n+4 := by
  let t := (s.advance live).child
  have short := (s.advance live).short
  have tm : t.M=s.a := short.1
  have tn : t.n=s.q := short.2.1
  have ta : t.a=s.M%s.a := short.2.2
  have ha := s.apos live
  have hm := s.mpos
  have one : s.M*s.q < s.a*s.n+s.M := by have := s.intercept; have := s.equation; omega
  have two : s.a*t.q < t.a*s.q+s.a := by
    have eq := t.equation
    have lim := t.intercept
    rw [tm,tn] at eq
    rw [tm] at lim
    omega
  have shrink : 2*t.a ≤ s.M := by rw [ta]; exact (euclid_half _ _ ha s.slope).le
  have a0 := t.slope.trans_eq tm
  have h1 := Nat.mul_le_mul_left t.a one.le
  have h2 := Nat.mul_lt_mul_of_pos_left two hm
  have h3 := Nat.mul_le_mul_right (s.a*s.n) shrink
  have h4 := Nat.mul_le_mul_right s.M a0.le
  have prod : (s.M*s.a)*(2*t.q)<(s.M*s.a)*(s.n+4) := by nlinarith only [h1,h2,h3,h4]
  exact (Nat.mul_lt_mul_left (Nat.mul_pos hm ha)).mp prod

end State
end Multiflow.Algorithm.ArithmeticDivision.FastFloor
