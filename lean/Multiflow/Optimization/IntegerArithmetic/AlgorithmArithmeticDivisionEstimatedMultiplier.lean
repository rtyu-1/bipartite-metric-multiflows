import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDyadicSeek
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox

/-! Use truncated reciprocal floor sums in both halves of a dyadic
multiplier search. Every returned multiplier is nonzero modulo the
order and has no coordinate in the forbidden tail. -/
namespace Multiflow.Algorithm.ArithmeticDivision.DyadicSeek
open Multiflow.AlgorithmArithmeticCG (Work)
open private all_tails from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionMultiplier

private def addEstimates (lo n q h E : ℕ) (hq : 0<q) : List ℕ → Work ℚ
  | [] => ⟨0,0⟩
  | a::as =>
    let r := estimateBad lo n q a h E hq
    let t := addEstimates lo n q h E hq as
    ⟨r.value+t.value,r.work+t.ops+1⟩

private theorem all_error (lo n q h E : ℕ) (hq : 0<q) (hh : h≤q) (he : 0<E) (xs : List ℕ) :
    |(addEstimates lo n q h E hq xs).value-((counts lo n q h hq xs).value:ℚ)| ≤
      (n:ℚ)*(2*(xs.length:ℚ)/(E:ℚ)) := by
  induction xs with
  | nil => simp [addEstimates,counts]
  | cons a xs ih =>
    simp only [addEstimates,counts,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_sub_add_comm]
    apply (abs_add_le ..).trans
    apply (add_le_add (estimateBad_error lo n q a h E hq hh he) ih).trans_eq
    ring

private theorem room (q k : ℕ) (hq : 2≤q) (small : 2^k ≤ q-1)
    (near : q-1<2*(2^k)) (xs : List ℕ) :
    let h := threshold q xs.length
    let E := 32*(xs.length+1)*(k+1)
    ((counts 1 (2^k) q h (by omega) xs).value:ℚ)/(2:ℚ)^k+
      (k:ℚ)*(2*(2*(xs.length:ℚ)/(E:ℚ))) < 1 := by
  let p := xs.length
  let h := threshold q p
  let P := 32*(p+1)*(k+1)
  let len := 2^k
  let count := (counts 1 len q h (by omega) xs).value
  have upper : h ≤ q := by dsimp [h,threshold]; exact Nat.sub_le .. 
  have all := all_tails q h (by omega) upper xs
  have cut := counts_split 0 1 (q-1) q h (by omega) upper xs
  rw [show 1+(q-1)=q by omega,Nat.zero_add] at cut
  have rest := counts_split 1 len (q-1-len) q h (by omega) upper xs
  rw [Nat.add_sub_of_le small] at rest
  let tail := (q-1)/(4*p)
  have tr : tail≤q := (Nat.div_le_self ..).trans (by omega)
  have cutEq : h=q-tail := by dsimp only [h,threshold,p,tail];rw [(natural_spec ..).1]
  have eq : q-h=tail := by omega
  rw [eq] at all
  change _ ≤ p*tail at all
  have pm : 4*(p*tail)≤q-1 := by rw [←Nat.mul_assoc];exact Nat.mul_div_le ..
  have few : 4*count≤q-1 := by dsimp only [count]; omega
  have half : 2*count < len := by change q-1<2*len at near; omega
  have lpos : (0:ℚ)<(len:ℚ) := by dsimp [len];positivity
  have positive : (0:ℚ)<(P:ℚ) := by dsimp [P];positivity
  have ld : (count:ℚ)/(len:ℚ)<1/2 := (div_lt_iff₀ lpos).mpr (by
    have t : 2*(count:ℚ)<(len:ℚ) := by exact_mod_cast half
    linarith)
  have error : (k:ℚ)*(2*(2*(p:ℚ)/(P:ℚ))) ≤ 1/2 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ positive]
    dsimp only [P]
    push_cast
    nlinarith only [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) k,mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) (Nat.cast_nonneg (α:=ℚ) p)]
  change (count:ℚ)/(2:ℚ)^k + (k:ℚ)*(2*(2*(p:ℚ)/(P:ℚ))) < 1
  have lenQ : (len:ℚ)=(2:ℚ)^k := by simp [len]
  rw [←lenQ];linarith

/-- Search at order q with graph-bounded integer data only. An arbitrary
input capacity never enters this residue computation. -/
def multiplier (q : ℕ) (hq : 2≤q) (xs : List ℕ) : Work ℕ :=
  let k := (q-1).log2
  let h := threshold q xs.length
  let E := 32*(xs.length+1)*(k+1)
  select (fun lo n => addEstimates lo n q h E (by omega) xs) k

theorem multiplier_spec (q : ℕ) (hq : 2≤q) (xs : List ℕ) :
    let t := (multiplier q hq xs).value
    0<t ∧ t<q ∧ ∀ a∈xs, (a*t)%q < threshold q xs.length := by
  let k := (q-1).log2
  let E := 32*(xs.length+1)*(k+1)
  let h := threshold q xs.length
  have pow : 2^k≤q-1 := by dsimp [k];rw [Nat.log2_eq_log_two];exact Nat.pow_log_le_self 2 (by omega)
  have next : q-1<2*(2^k) := by
    dsimp [k];rw [Nat.log2_eq_log_two,Nat.mul_comm,←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hh : h≤q := by dsimp [h,threshold]; exact Nat.sub_le ..
  obtain ⟨pos,last,ok⟩ := correct q h k (by omega) hh xs _
    (2*(xs.length:ℚ)/(E:ℚ)) (fun a n => all_error a n q h E (by omega) hh (by dsimp [E];positivity) xs)
    (room q k hq pow next xs)
  exact ⟨pos,last.trans_lt (by omega),ok⟩

end Multiflow.Algorithm.ArithmeticDivision.DyadicSeek
