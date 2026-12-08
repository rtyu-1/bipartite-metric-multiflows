import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloor

/-! A threshold event is counted by two Euclidean floor sums. The interval
can have exponentially many integers in the bound on operand lengths. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset

structure IntervalCount where
  value : Nat
  work : Nat

/-- Count t in [lo,lo+n) such that the residue of a*t modulo q is at least h.
One multiplication supplies the common shift, and subtracting the two floor
sums recovers the count. The work includes all four local scalar operations. -/
def countBad (lo n q a h : Nat) (hq : 0<q) : IntervalCount :=
  let base := a*lo
  let offset := q-h
  let high := floorSum n q a (base+offset) hq
  let low := floorSum n q a base hq
  ⟨high.value-low.value,high.work+low.work+4⟩

private theorem carry (x q h : Nat) (hq : 0<q) (hh : h≤q) :
    (x+(q-h))/q = x/q + (if h≤x%q then 1 else 0) := by
  have rearrange : x+(q-h)=q*(x/q)+(x%q+(q-h)) := by
    rw [←Nat.add_assoc,Nat.div_add_mod]
  rw [rearrange,Nat.mul_add_div hq]
  have small := Nat.mod_lt x hq
  split
  · apply congrArg
    apply Nat.div_eq_of_lt_le <;> omega
  · apply congrArg
    exact Nat.div_eq_of_lt (by omega)

theorem countBad_exact (lo n q a h : Nat) (hq : 0<q) (hh : h≤q) :
    (countBad lo n q a h hq).value =
      ∑ i ∈ range n, if h≤(a*(lo+i))%q then 1 else 0 := by
  have sumEq : floorTotal n q a (a*lo+(q-h))=floorTotal n q a (a*lo)+
      ∑ i ∈ range n, if h≤(a*(lo+i))%q then 1 else 0 := by
    unfold floorTotal
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←Nat.add_assoc,carry _ q h hq hh]
    rw [Nat.mul_add,Nat.add_comm (a*lo) (a*i)]
  simp only [countBad,floorSum_correct,sumEq]
  omega

/-- Both shifted intercepts use at most twice the original bit budget plus
one. This yields an interval count in O(K²) exact arithmetic operations. -/
theorem countBad_work {lo n q a h K : Nat} (hq : 0<q)
    (hl : lo<2^K) (hn : n<2^K) (hm : q<2^K) (ha : a<2^K) :
    (countBad lo n q a h hq).work≤2*((29+36*(2*K+1))*(2*(2*K+1)+1))+4 := by
  let B := 2^K
  have positive : 0<B := Nat.pow_pos (by decide)
  have pw : 2^(2*K+1)=B*B*2 := by rw [show 2*K+1=K+K+1 by omega,pow_succ,pow_add]
  have big : B≤B*B := Nat.le_mul_of_pos_right _ positive
  have prod := Nat.mul_le_mul (show a≤B by omega) (show lo≤B by omega)
  have base : a*lo<2^(2*K+1) := by rw [pw];omega
  have offset : a*lo+(q-h)<2^(2*K+1) := by rw [pw];omega
  have lift : 2^K≤2^(2*K+1) := by rw [pw];change B≤_;omega
  have lower := (floorSum_bounds hq (hn.trans_le lift) (hm.trans_le lift) (ha.trans_le lift) base).2
  have upper := (floorSum_bounds hq (hn.trans_le lift) (hm.trans_le lift) (ha.trans_le lift) offset).2
  dsimp only [countBad];omega

end Multiflow.Algorithm.ArithmeticDivision
