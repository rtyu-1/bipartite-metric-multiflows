import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionCounts

/-! Search for a cyclic multiplier by bisection with the total bad-coordinate
count as invariant. Only the left half is counted at each descent. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset

/-- Sum threshold violations over the coordinates, including multiplicity. -/
def counts (lo n q h : Nat) (hq : 0<q) : List Nat → IntervalCount
  | [] => ⟨0,0⟩
  | a::as =>
    let c := countBad lo n q a h hq
    let cs := counts lo n q h hq as
    ⟨c.value+cs.value,c.work+cs.work+1⟩

theorem counts_split (lo l r q h : Nat) (hq : 0<q) (hh : h≤q) (slopes : List Nat) :
    (counts lo (l+r) q h hq slopes).value=
      (counts lo l q h hq slopes).value+(counts (lo+l) r q h hq slopes).value := by
  induction slopes with
  | nil => rfl
  | cons a as ih =>
    simp only [counts,ih,countBad_exact _ _ _ _ _ hq hh,Finset.sum_range_add,Nat.add_assoc]
    omega

private theorem no_bad (lo q h : Nat) (hq : 0<q) (hh : h≤q) (slopes : List Nat)
    (zero : (counts lo 1 q h hq slopes).value=0) : ∀ a ∈ slopes, (a*lo)%q<h := by
  induction slopes with
  | nil => simp
  | cons a as ih =>
    simp only [counts,countBad_exact _ _ _ _ _ hq hh,Finset.sum_range_one,Nat.add_zero] at zero
    by_cases hit : h≤a*lo%q
    · simp only [hit,if_true] at zero;omega
    · simp only [hit,if_false,zero_add] at zero
      intro x hx
      rcases List.mem_cons.mp hx with rfl | other
      · omega
      · exact ih zero _ other

private theorem counts_work {lo n q h K : Nat} (hq : 0<q) (hl : lo<2^K) (hn : n<2^K)
    (hm : q<2^K) (slopes : List Nat) (small : ∀ a ∈ slopes, a<2^K) :
    (counts lo n q h hq slopes).work≤slopes.length*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5) := by
  induction slopes with
  | nil => simp [counts]
  | cons a as ih =>
    have c := countBad_work (h:=h) hq hl hn hm (small a (by simp))
    have cs := ih (fun x hx => small x (by simp [hx]))
    rw [List.length_cons,Nat.succ_mul]
    dsimp only [counts]
    omega

structure SearchAnswer where
  index : Nat
  rounds : Nat
  work : Nat

/-- Given fewer bad events than the length of the interval, select a point
with none of the bad events. No search over the elements of the interval
appears in the implementation. -/
def seek (lo n q h : Nat) (hq : 0<q) (slopes : List Nat) : SearchAnswer :=
  if n≤1 then ⟨lo,0,1⟩ else
    let half := natural n 2
    let c := counts lo half.quot q h hq slopes
    if c.value<half.quot then
      let s := seek lo half.quot q h hq slopes
      ⟨s.index,1+s.rounds,2+half.work+c.work+s.work⟩
    else
      let s := seek (lo+half.quot) (n-half.quot) q h hq slopes
      ⟨s.index,1+s.rounds,4+half.work+c.work+s.work⟩
termination_by n
decreasing_by all_goals rw [(natural_spec ..).1];omega

theorem seek_correct (lo n q h : Nat) (hq : 0<q) (hh : h≤q) (slopes : List Nat)
    (few : (counts lo n q h hq slopes).value<n) :
    let t := (seek lo n q h hq slopes).index
    lo≤t ∧ t<lo+n ∧ ∀ a ∈ slopes, (a*t)%q<h := by
  rw [seek]
  dsimp only
  split
  · rename_i small
    have one : n=1 := by omega
    subst n
    dsimp only
    exact ⟨by omega,by omega,no_bad lo q h hq hh slopes (by omega)⟩
  · rename_i many
    split
    · rename_i left
      have ok := seek_correct lo (natural n 2).quot q h hq hh slopes left
      have half := (natural_spec n 2).1
      dsimp only at ok ⊢
      exact ⟨ok.1,by omega,ok.2.2⟩
    · rename_i right
      let k := (natural n 2).quot
      have half : k=n/2 := (natural_spec ..).1
      have total := counts_split lo k (n-k) q h hq hh slopes
      rw [show k+(n-k)=n by omega] at total
      have rfew : (counts (lo+k) (n-k) q h hq slopes).value<n-k := by
        change ¬ (counts lo k q h hq slopes).value<k at right
        omega
      have ok := seek_correct (lo+k) (n-k) q h hq hh slopes rfew
      dsimp only at ok ⊢
      change lo≤(seek (lo+k) (n-k) q h hq slopes).index ∧
        (seek (lo+k) (n-k) q h hq slopes).index<lo+n ∧ _
      exact ⟨by omega,by omega,ok.2.2⟩
termination_by n
decreasing_by all_goals rw [(natural_spec ..).1];omega

/-- With a graph-bound K on all four numerical classes, a round costs
O(pK²+K) and there are at most K rounds. The accounting includes the
bisection, interval update, and the final singleton test. -/
theorem seek_bounds {lo n q h K : Nat} (hq : 0<q) (range : lo+n≤q) (hm : q<2^K)
    (slopes : List Nat) (small : ∀ a ∈ slopes,a<2^K) (d : Nat) (width : n≤2^d) :
    let s := seek lo n q h hq slopes
    let cost := 6+6*K+slopes.length*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5)
    s.rounds≤d ∧ s.work≤1+d*cost := by
  rw [seek]
  dsimp only
  split
  · dsimp only;constructor <;> omega
  · rename_i many
    have bits := (natural_spec n 2).1
    have nz : 0<d := by
      cases d with
      | zero => simp only [pow_zero] at width;omega
      | succ d => exact Nat.succ_pos _
    have pw : 2^d=2^(d-1)*2 := by
      conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
    rw [pw] at width
    let cost := 6+6*K+slopes.length*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5)
    have payment : d*cost=(d-1)*cost+cost := by
      conv_lhs => rw [show d=(d-1)+1 by omega,Nat.add_mul,Nat.one_mul]
    have find := counts_work (h:=h) hq (show lo<2^K by omega)
      (show (natural n 2).quot<2^K by omega) hm slopes small
    have half := natural_work_of_lt_pow n 2 K (by omega)
    split
    · have child := seek_bounds (lo:=lo) (n:=(natural n 2).quot) (h:=h) hq (by omega)
        hm slopes small (d-1) (by omega)
      dsimp only at child ⊢
      dsimp only [cost] at payment
      constructor <;> omega
    · have child := seek_bounds (lo:=lo+(natural n 2).quot) (n:=n-(natural n 2).quot) (h:=h)
        hq (by omega) hm slopes small (d-1) (by omega)
      dsimp only at child ⊢
      dsimp only [cost] at payment
      constructor <;> omega
termination_by n
decreasing_by all_goals rw [(natural_spec ..).1];omega

end Multiflow.Algorithm.ArithmeticDivision
