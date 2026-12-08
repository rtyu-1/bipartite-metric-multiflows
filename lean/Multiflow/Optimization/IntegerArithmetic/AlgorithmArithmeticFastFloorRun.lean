import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloor

namespace Multiflow.Algorithm.ArithmeticDivision.FastFloor
open Finset
open private smooth smooth_error from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox

inductive Trace (N E : ℕ) : State → ℕ → Prop
  | stop (s : State) : Trace N E s 0
  | step (s : State) (big : 8<s.n) (far : N<s.q*E) (many : 2≤s.q)
      {length : ℕ} (tail : Trace N E (s.advance (by omega)).child length) : Trace N E s (length+1)

private theorem Trace.reach {N E : ℕ} (j : ℕ) {s : State} {length : ℕ} (t : Trace N E s length)
    (more : 2*j<length) : ∃ x, 8<x ∧ N<x*E ∧ 2^j*(x-3)≤s.n-3 := by
  induction j generalizing s length with
  | zero =>
    cases t with
    | stop => omega
    | step s big far many _ => exact ⟨s.n,big,far.trans_le (Nat.mul_le_mul_right E s.smaller),by simp⟩
  | succ j ih =>
    cases t with
    | stop => omega
    | step s big _ many a =>
      cases a with
      | stop => omega
      | step _ _ _ many' tail =>
        let t := (s.advance (by omega : 0<s.q)).child
        obtain ⟨x,large,far,bound⟩ := ih tail (by omega)
        have two := s.two_heights (by omega : 0<s.q)
        have next := (t.advance ((by decide : 0<2).trans_le many')).short.2.1
        rw [next] at bound
        change 2*t.q < s.n+4 at two
        refine ⟨x,large,far,?_⟩
        rw [pow_succ,Nat.mul_right_comm]
        omega

theorem Trace.length_bound {N E : ℕ} {s : State} {length : ℕ} (t : Trace N E s length)
    (start : s.n≤N) : length ≤ 2*Nat.clog 2 (3*E) := by
  by_contra! long
  obtain ⟨x,large,far,bound⟩ := t.reach (Nat.clog 2 (3*E)) long
  have power := Nat.le_pow_clog (by decide : 1<2) (3*E)
  have powerMul := Nat.mul_le_mul_right (x-3) power
  have comp := Nat.mul_le_mul_right E (show x≤3*(x-3) by omega)
  nlinarith only [far,bound,powerMul,comp,start,Nat.sub_le s.n 3]

private def direct (s : State) : Estimate :=
  let cells := List.ofFn fun i : Fin s.n => natural (s.a*i.val+s.b) s.M
  ⟨((cells.map Result.quot).sum:ℕ), (cells.map Result.work).sum+3*s.n,1⟩

private theorem direct_value (s : State) : (direct s).value=(floorTotal s.n s.M s.a s.b:ℚ) := by
  simp only [direct,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,(natural_spec ..).1,floorTotal,Finset.sum_range]

private theorem direct_work (s : State) (small : s.n≤8) : (direct s).work≤240 := by
  have cell (i : Fin s.n) : (natural (s.a*i.val+s.b) s.M).work≤27 := by
    have h : s.a*i.val+s.b < (2^4)*s.M := by
      have lim := Nat.mul_le_mul s.slope.le (show i.val≤8 by omega)
      have b := s.intercept
      nlinarith only [lim,b,s.mpos]
    have bound := positive_work 4 _ _ s.mpos h
    simpa [natural,s.mpos] using bound.trans (by decide : 1+6*4 ≤ 26)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cell i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change (∑ i : Fin s.n, (natural (s.a*i.val+s.b) s.M).work) ≤ s.n*27 at total
  simp only [direct,List.map_ofFn,Fin.sum_ofFn,Function.comp_def]
  omega

/-- The arithmetic bound stores only a logarithm of the precision, in a
proof field. The recurrence itself consults only the carried state. -/
structure Report (N E : ℕ) (s : State) extends Estimate where
  depth : ℕ
  trace : Trace N E s depth
  error : 0<E → 0≤value-(floorTotal s.n s.M s.a s.b:ℚ) ∧ value-(floorTotal s.n s.M s.a s.b:ℚ)≤(N:ℚ)/E
  spent : work ≤ (depth+1)*(300+20*Nat.clog 2 (3*E))

private theorem zero_error (N E : ℕ) : (0:ℚ)≤0 ∧ (0:ℚ)≤(N:ℚ)/E := ⟨le_rfl,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

private theorem one_quot (s : State) (one : s.q=1) : s.r<s.a*s.n := by
  have h := s.equation
  rw [one,Nat.mul_one] at h
  have l := s.intercept
  omega

private theorem add_bill (x y d L : ℕ) (bound : x≤14+18*L) (rest : y≤(d+1)*(300+20*L)) :
    x+6+y ≤ (d+1+1)*(300+20*L) := by rw [Nat.succ_mul]; omega

def run (N E : ℕ) (s : State) (start : s.n≤N) : Report N E s := by
  if small : s.n≤8 then
    let out := direct s
    exact ⟨⟨out.value,out.work+1,1⟩,0,.stop s,fun _ => by simp only [out,direct_value,sub_self]; exact zero_error N E,
      by have := direct_work s small; dsimp [out]; omega⟩
  else if empty : s.q=0 then
    have z : floorTotal s.n s.M s.a s.b=0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hi' := Nat.mul_le_mul_left s.a (Finset.mem_range.mp hi).le
      apply Nat.div_eq_of_lt
      have eq := s.equation
      rw [empty,Nat.mul_zero,Nat.zero_add] at eq
      have lim := s.residue
      omega
    exact ⟨⟨0,2,1⟩,0,.stop s,fun _ => by simp only [z,Nat.cast_zero,sub_self]; exact zero_error N E,by dsimp only; omega⟩
  else if cut : s.q*E≤N then
    let a := smooth s.q s.a s.M s.r
    exact ⟨⟨a,12,1⟩,0,.stop s,fun hE => by
      rw [s.reciprocal (by omega)]
      have hs := smooth_error s.q s.a s.M s.r (s.apos (by omega))
      exact ⟨hs.1,hs.2.trans ((le_div_iff₀ (by exact_mod_cast hE : 0<(E:ℚ))).2 (by exact_mod_cast cut))⟩,by dsimp only; omega⟩
  else if one : s.q=1 then
    let u := positive s.r s.a (s.apos (by omega))
    let k := Nat.clog 2 (3*E)
    have lo : s.n<E := by rw [one,Nat.one_mul] at cut; omega
    have bits : E≤2^k := (by omega : E≤3*E).trans (Nat.le_pow_clog (by decide) _)
    have bound : s.r<2^k*s.a := (one_quot s one).trans_le (by rw [Nat.mul_comm s.a]; exact Nat.mul_le_mul_right _ (lo.le.trans bits))
    have cost := positive_work k _ _ (s.apos (by omega)) bound
    exact ⟨⟨u.quot,u.work+5,1⟩,0,.stop s,fun _ => by
      rw [s.reciprocal (by omega),one]; simp only [floorTotal,Finset.sum_range_one,Nat.mul_zero,Nat.zero_add]
      have eq : u.quot=s.r/s.a := by simpa [natural,s.apos (by omega),u] using (natural_spec s.r s.a).1
      rw [eq,sub_self]; exact zero_error N E,by change (positive _ _ _).work+5 ≤ _; dsimp [k] at cost; omega⟩
  else
    have live : 0<s.q := by omega
    let mv := s.advance live
    have nn : mv.child.n≤N := (mv.short.2.1.trans_le s.smaller).trans start
    let child := run N E mv.child nn
    have bits : 2*E≤2^(Nat.clog 2 (3*E)) := (by omega : 2*E≤3*E).trans (Nat.le_pow_clog (by decide) _)
    have cost := s.advance_work N E (Nat.clog 2 (3*E)) start (by omega) (by omega) bits
    exact ⟨⟨mv.constant+child.value,mv.ops+6+child.work,1+child.calls⟩,child.depth+1,
      .step s (by omega) (by omega) (by omega) child.trace,fun hE => by
        rw [s.reciprocal live,mv.law,add_sub_add_left_eq_sub]; exact child.error hE,
      add_bill mv.ops child.work child.depth _ cost child.spent⟩
termination_by s.M
decreasing_by exact mv.short.1.trans_lt s.slope

end Multiflow.Algorithm.ArithmeticDivision.FastFloor
