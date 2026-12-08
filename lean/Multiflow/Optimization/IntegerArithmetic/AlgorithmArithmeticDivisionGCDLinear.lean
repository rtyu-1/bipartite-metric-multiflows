import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionOrder
import Batteries.Tactic.OpenPrivate

/-! Charge the actual quotient digits visited by Euclid to the decrease
of the operand logarithms. Consecutive remainder steps halve the older
operand even when the two input logarithms agree. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open private entry_cost from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionOrder

private theorem quotient_bits {a b : ℕ} (hb : 0<b) (order : b≤a) :
    (natural a b).work ≤ 2+6*(1+(Nat.log 2 a - Nat.log 2 b)) := by
  let k := 1+(Nat.log 2 a-Nat.log 2 b)
  have levels := Nat.log_mono_right (b:=2) order
  have exponent : k+Nat.log 2 b = (Nat.log 2 a).succ := by dsimp [k]; omega
  have ratio : a < 2^k*b := calc
    a < 2^(Nat.log 2 a).succ := Nat.lt_pow_succ_log_self (by decide) _
    _ = 2^k*2^(Nat.log 2 b) := by rw [←pow_add,exponent]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hb.ne')
  have step := positive_work k a b hb ratio
  simp only [natural,dif_pos hb]
  dsimp [k] at step
  omega

private theorem sorted (a b : ℕ) (order : b≤a) :
    (boundedGCD a b).work ≤ 16*(1+Nat.log 2 a+Nat.log 2 b) := by
  rw [boundedGCD]
  dsimp only
  split
  · dsimp only; omega
  · rename_i hb
    have bp : 0<b := by omega
    have L := Nat.log_mono_right (b:=2) order
    have step := quotient_bits bp order
    split
    · dsimp only; omega
    · rename_i live
      let r := (natural a b).rem
      have rp : 0<r := Nat.pos_of_ne_zero live
      have rr : r=a%b := (natural_spec a b).2
      have rb : r<b := rr.trans_lt (Nat.mod_lt _ bp)
      have ab : b<a := lt_of_le_of_ne order fun eq => by simp [eq,rr] at rp
      have half : 2*r < a := rr ▸ euclid_half _ _ bp ab
      have grow : Nat.log 2 r + 1 ≤ Nat.log 2 a := by
        apply (Nat.pow_le_iff_le_log (by decide) (bp.trans_le order).ne').1
        rw [pow_succ',Nat.mul_comm 2]
        calc
          _ ≤ r*2 := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 rp.ne')
          _ ≤ _ := (Nat.mul_comm r 2).trans_le half.le
      have lr := Nat.log_mono_right (b:=2) rb.le
      have tail := sorted b r rb.le
      dsimp only
      change (boundedGCD b r).work+(natural a b).work+2≤_
      omega
termination_by b
decreasing_by exact rb

/-- For arbitrary order, the first Euclidean step either starts with the
larger operand or swaps the two at constant cost. -/
theorem boundedGCD_linear {a b K : ℕ} (ab : a<2^K) (bb : b<2^K) :
    (boundedGCD a b).work≤48*(K+1) := by
  have bits {x : ℕ} (h : x<2^K) : Nat.log 2 x≤K := by
    by_cases eq : x=0
    · simp [eq]
    · exact ((Nat.lt_pow_iff_log_lt (by decide) eq).1 h).le
  have A := bits ab
  have B := bits bb
  by_cases order : b≤a
  · have s := sorted a b order; omega
  · have lt : a<b := by omega
    have bp : 0<b := Nat.zero_lt_of_lt lt
    have enough := sorted b a lt.le
    have facts : (natural a b).rem=a ∧ (natural a b).work=2 := by
      have base : positive a b bp = ⟨0,a,1⟩ := by rw [positive,if_pos lt]
      simp only [natural,dif_pos bp,base]; decide
    rw [boundedGCD]
    dsimp only
    rw [dif_neg bp.ne',facts.1,facts.2]
    split <;> dsimp only <;> omega

theorem common_linear {d K : ℕ} (hd : 0<d) (bits : d<2^K) (as : List ℕ) (small : ∀a∈as,a<2^K) :
    (common d as).work ≤ 48*as.length*(K+1) := by
  induction as with
  | nil => simp [common]
  | cons a as ih =>
    have ddiv : columnGCD d as ∣ d := ((dvd_columnGCD ..).mp (dvd_refl _)).1
    have step := boundedGCD_linear ((common_exact d as).trans_lt ((Nat.le_of_dvd hd ddiv).trans_lt bits)) (small a (by simp))
    have rest := ih (fun x hx => small x (by simp [hx]))
    simp only [common,List.length_cons]
    nlinarith only [step,rest]

theorem reduceOrder_linear {d K : ℕ} (hd : 0<d) (bits : d<2^K) (as : List ℕ) (small : ∀a∈as,a<2^K) :
    (reduceOrder d as).work ≤ 64*(as.length+1)*(K+1) := by
  have cg := common_linear hd bits as small
  have div := natural_work_of_lt_pow d (common d as).value K bits
  have rest := entry_cost (g:=(common d as).value) as small
  dsimp only [reduceOrder]
  nlinarith only [cg,div,rest,Nat.zero_le K,Nat.zero_le as.length,Nat.zero_le (as.length*K)]

end Multiflow.Algorithm.ArithmeticDivision
