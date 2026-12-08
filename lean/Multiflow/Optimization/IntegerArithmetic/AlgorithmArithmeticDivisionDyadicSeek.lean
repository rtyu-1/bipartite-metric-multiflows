import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionMultiplier
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG
import Mathlib.Tactic.FieldSimp

/-! A dyadic multiplier search permits approximate hit counts. All
halves have equal length, so comparing their two estimates costs a
fixed increase in the permitted hit density. Exact counts occur only
in the correctness proof. -/
namespace Multiflow.Algorithm.ArithmeticDivision.DyadicSeek
open Multiflow.AlgorithmArithmeticCG (Work)
open private all_tails from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionMultiplier
open private no_bad from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionSearch

private def powers : ℕ → ℕ × List ℕ
  | 0 => (1,[])
  | k+1 => let a := powers k; (a.1+a.1,a.1::a.2)

private theorem power_size (k : ℕ) : (powers k).1 = 2^k := by
  induction k with | zero => rfl | succ k ih => simp [powers,ih,pow_succ,Nat.mul_two]

private def loop (estimate : ℕ → ℕ → Work ℚ) (lo : ℕ) : List ℕ → Work ℕ
  | [] => ⟨lo,0⟩
  | half::hs =>
    let mid := lo+half
    let a := estimate lo half
    let b := estimate mid half
    let t := loop estimate (if a.value ≤ b.value then lo else mid) hs
    ⟨t.value,a.ops+b.ops+t.ops+3⟩

/-- Start at the first nonzero multiplier, with a block of 2^k integers. -/
def select (estimate : ℕ → ℕ → Work ℚ) (k : ℕ) : Work ℕ :=
  let r := loop estimate 1 (powers k).2
  ⟨r.value,r.ops+k⟩

private theorem selects (estimate : ℕ → ℕ → Work ℚ) (lo k : ℕ) :
    let i := (loop estimate lo (powers k).2).value
    lo ≤ i ∧ i < lo+2^k := by
  induction k generalizing lo with
  | zero => simp [powers,loop]
  | succ k ih =>
    simp only [powers,loop,power_size]
    split <;> rename_i choice
    · obtain ⟨l,r⟩ := ih lo
      exact ⟨l,r.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _)⟩
    · obtain ⟨l,r⟩ := ih (lo+2^k)
      exact ⟨(Nat.le_add_right ..).trans l,by simpa only [pow_succ,Nat.mul_two,Nat.add_assoc] using r⟩

private def density (count : ℕ → ℕ → ℕ) (lo n : ℕ) : ℚ := (count lo n:ℚ)/n

private theorem side_bound (x y a b ε : ℚ)
    (hx : |a-x| ≤ ε) (hy : |b-y| ≤ ε) :
    (if a≤b then x else y) ≤ (x+y)/2+2*ε := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp hx
  obtain ⟨y₁,y₂⟩ := abs_le.mp hy
  have pos := (abs_nonneg (a-x)).trans hx
  split <;> linarith

private theorem density_bound (count : ℕ → ℕ → ℕ) (estimate : ℕ → ℕ → Work ℚ) (ε : ℚ)
    (splitCount : ∀ a n, count a (n+n)=count a n + count (a+n) n)
    (approx : ∀ a n, |(estimate a n).value-(count a n:ℚ)| ≤ (n:ℚ)*ε)
    (lo k : ℕ) :
    (count (loop estimate lo (powers k).2).value 1 : ℚ) ≤ density count lo (2^k)+(k:ℚ)*(2*ε) := by
  induction k generalizing lo with
  | zero => simp [powers,loop,density]
  | succ k ih =>
    let n := 2^k
    let mid := lo+n
    let a := (estimate lo n).value
    let b := (estimate mid n).value
    let next := if a≤b then lo else mid
    have pos : (0:ℚ)<(n:ℚ) := by dsimp [n];positivity
    have choice := side_bound (count lo n) (count mid n) a b ((n:ℚ)*ε)
      (approx lo n) (approx mid n)
    have sum : (count lo (n+n):ℚ) = (count lo n:ℚ)+(count mid n:ℚ) := by exact_mod_cast splitCount lo n
    have chosen : (count next n:ℚ) ≤ (count lo (n+n):ℚ)/2+2*((n:ℚ)*ε) := by
      rw [sum]
      dsimp only [next]
      split <;> split_ifs at choice <;> assumption
    have step : density count next n ≤ density count lo (n+n)+2*ε := by
      unfold density
      rw [Nat.cast_add,div_le_iff₀ pos]
      have eq : (count lo (n+n):ℚ)/((n:ℚ)+n)*n = (count lo (n+n):ℚ)/2 := by
        field_simp [pos.ne',show (n:ℚ)+n≠0 by positivity];ring
      rw [add_mul,eq]
      linarith only [chosen]
    have rec := ih next
    simp only [powers,loop,power_size,Nat.cast_succ,pow_succ,Nat.mul_two]
    change (count (loop estimate next (powers k).2).value 1 : ℚ) ≤ density count lo (n+n)+((k:ℚ)+1)*(2*ε)
    change _ ≤ density count next n+(k:ℚ)*(2*ε) at rec
    linarith only [rec,step]

theorem select_work (estimate : ℕ → ℕ → Work ℚ) (k cost : ℕ)
    (bound : ∀ i n, (estimate i n).ops ≤ cost) :
    (select estimate k).ops ≤ k*(2*cost+4) := by
  have scan (j lo : ℕ) : (loop estimate lo (powers j).2).ops ≤ j*(2*cost+3) := by
    induction j generalizing lo with
    | zero => simp [powers,loop]
    | succ j ih =>
      simp only [powers,loop,Nat.succ_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (bound ..) (bound ..)) (ih _)) 3).trans_eq (by ring)
  exact (Nat.add_le_add_right (scan k 1) k).trans_eq (by ring)

/-- The input interval is [1,2^k+1). A low initial density and a total
rounding allowance below one imply that the selected multiplier avoids
every forbidden coordinate residue. -/
theorem correct (q h k : ℕ) (hq : 0<q) (hh : h≤q) (slopes : List ℕ)
    (estimate : ℕ → ℕ → Work ℚ) (ε : ℚ)
    (approx : ∀ a n, |(estimate a n).value-((counts a n q h hq slopes).value:ℚ)| ≤ (n:ℚ)*ε)
    (room : ((counts 1 (2^k) q h hq slopes).value:ℚ)/((2:ℚ)^k)+(k:ℚ)*(2*ε) < 1) :
    let t := (select estimate k).value
    0<t ∧ t ≤ 2^k ∧ ∀ a ∈ slopes, (a*t)%q<h := by
  let count := fun lo n => (counts lo n q h hq slopes).value
  let t := (select estimate k).value
  have h := density_bound count estimate ε (fun a n => counts_split a n n q h hq hh slopes) approx 1 k
  have lt : (count t 1 : ℚ)<1 := h.trans_lt (by simpa [density,count] using room)
  have one : count t 1 < 1 := by exact_mod_cast lt
  have z : count t 1=0 := by omega
  obtain ⟨lo,hi⟩ := selects estimate 1 k
  exact ⟨lo,by dsimp [t,select];omega,no_bad t q _ hq hh slopes z⟩

end Multiflow.Algorithm.ArithmeticDivision.DyadicSeek
