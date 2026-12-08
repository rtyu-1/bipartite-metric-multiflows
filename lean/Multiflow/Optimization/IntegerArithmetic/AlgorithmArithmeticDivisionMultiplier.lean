import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionSearch
import Mathlib.Data.Nat.ModEq

/-! Initial density bound for the cyclic multiplier search, including
noncoprime slopes. A fibre of identical residues is spread over the adjacent
block of gcd(q,a) slots, giving an injection into the entire upper tail. -/
namespace Multiflow.Algorithm.ArithmeticDivision
open Finset

theorem upper_tail (q a h : Nat) (hq : 0<q) (hh : h≤q) :
    (countBad 0 q q a h hq).value≤q-h := by
  let g := q.gcd a
  let k := q/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hq
  have gq : g∣q := Nat.gcd_dvd_left ..
  have ga : g∣a := Nat.gcd_dvd_right ..
  have gk : g*k=q := Nat.mul_div_cancel' gq
  have kp : 0<k := by
    apply Nat.pos_of_ne_zero
    intro kz
    rw [kz,Nat.mul_zero] at gk
    omega
  let r (t : Nat) := a*t%q
  have grd (t : Nat) : g∣r t := (Nat.dvd_mod_iff gq).mpr (Nat.dvd_mul_right_of_dvd ga t)
  have block (t : Nat) : r t+g≤q := by
    rcases grd t with ⟨j,eq⟩
    have small : r t<q := Nat.mod_lt _ hq
    have jk : j<k := (Nat.mul_lt_mul_left gp).mp (by rwa [←eq,gk])
    have bound := Nat.mul_le_mul_left g (show j+1≤k by omega)
    rwa [Nat.mul_add,Nat.mul_one,gk,←eq] at bound
  have digit {t : Nat} (lt : t<q) : t/k<g := (Nat.div_lt_iff_lt_mul kp).mpr (by rwa [gk])
  let spread (t : Nat) := r t+t/k
  let bad := (Finset.range q).filter fun t=>h≤r t
  have into : ∀ t∈bad, spread t ∈ Ico h q := by
    intro t ht
    obtain ⟨rt,tail⟩ := mem_filter.mp ht
    have high := block t
    have low := digit (mem_range.mp rt)
    change h≤r t at tail
    exact mem_Ico.mpr ⟨tail.trans (Nat.le_add_right _ _),(Nat.add_lt_add_left low (r t)).trans_le high⟩
  have inj : (bad : Set Nat).InjOn spread := by
    intro t ht u hu eq
    have dt := digit (mem_range.mp (mem_filter.mp ht).1)
    have du := digit (mem_range.mp (mem_filter.mp hu).1)
    have tag (x : Nat) (d : x/k<g) : spread x%g=x/k := by
      simp only [spread,Nat.add_mod,Nat.mod_eq_zero_of_dvd (grd x),Nat.zero_add,
        Nat.mod_eq_of_lt d]
    have same : t/k=u/k := by rw [←tag t dt,eq,tag u du]
    change r t+t/k=r u+u/k at eq
    have residues : a*t ≡ a*u [MOD q] := show r t=r u by omega
    have low : t%k=u%k := residues.cancel_left_div_gcd hq
    have td := Nat.div_add_mod t k
    rw [same,low,Nat.div_add_mod] at td
    exact td.symm
  have card := Finset.card_le_card_of_injOn spread into inj
  rw [Nat.card_Ico] at card
  rw [countBad_exact _ _ _ _ _ hq hh]
  simp only [Nat.zero_add]
  rw [←Finset.sum_filter]
  simpa [bad,r] using card

private theorem all_tails (q h : Nat) (hq : 0<q) (hh : h≤q) (slopes : List Nat) :
    (counts 0 q q h hq slopes).value≤slopes.length*(q-h) := by
  induction slopes with
  | nil => simp [counts]
  | cons a as ih =>
    have tail := upper_tail q a h hq hh
    rw [List.length_cons,Nat.succ_mul]
    dsimp only [counts];omega

/-- h equals floor(q*(1-1/(4p)))+1 when p>0. The form using a
nonnegative complement also covers a list with no coordinates. -/
def threshold (q p : Nat) := q-(natural (q-1) (4*p)).quot

theorem initial_density (q : Nat) (hq : 2≤q) (slopes : List Nat) :
    (counts 1 (q-1) q (threshold q slopes.length) (by omega) slopes).value<q-1 := by
  let p := slopes.length
  let cut := (q-1)/(4*p)
  have ch : threshold q slopes.length=q-cut := by rw [threshold,(natural_spec ..).1]
  have hh : threshold q slopes.length≤q := Nat.sub_le ..
  have density := all_tails q _ (by omega) hh slopes
  have split := counts_split 0 1 (q-1) q _ (by omega) hh slopes
  rw [show 1+(q-1)=q by omega,Nat.zero_add] at split
  have cq : cut≤q := (Nat.div_le_self _ _).trans (by omega)
  have eq : q-threshold q slopes.length=cut := by omega
  rw [eq] at density
  change (counts ..).value ≤ p*cut at density
  have four : 4*(p*cut)≤q-1 := by rw [←Nat.mul_assoc];exact Nat.mul_div_le ..
  omega

/-- Integer form of r/q ≤ 1 - 1/(4p), without rational rounding. -/
theorem threshold_iff {q p r : Nat} (hq : 0<q) (hp : 0<p) (hr : r<q) :
    r<threshold q p ↔ (4*p)*r+q≤(4*p)*q := by
  let N := 4*p
  have pos : 0<N := Nat.mul_pos (by decide) hp
  rw [threshold,(natural_spec ..).1]
  have total : N*r+N*(q-r)=N*q := by rw [←Nat.mul_add,show r+(q-r)=q by omega]
  have cmp : (q-1)/N<q-r ↔ q-1<(q-r)*N := Nat.div_lt_iff_lt_mul pos
  rw [Nat.mul_comm (q-r) N] at cmp
  change r<q-(q-1)/N ↔ N*r+q≤N*q
  omega

/-- The routine deterministically returns a multiplier in [1,q), whose
fractional coordinates satisfy the required threshold simultaneously. -/
def goodMultiplier (q : Nat) (slopes : List Nat) (hq : 2≤q) : SearchAnswer :=
  let width := q-1
  let small := natural width (4*slopes.length)
  let s := seek 1 width q (q-small.quot) (by omega) slopes
  ⟨s.index,s.rounds,s.work+small.work+3⟩

theorem goodMultiplier_correct (q : Nat) (slopes : List Nat) (hq : 2≤q) :
    let t := (goodMultiplier q slopes hq).index
    1≤t ∧ t<q ∧ ∀ a ∈ slopes, a*t%q<threshold q slopes.length := by
  have h := seek_correct 1 (q-1) q _ (by omega) (show threshold q slopes.length≤q from Nat.sub_le ..)
    slopes (initial_density q hq slopes)
  simpa only [goodMultiplier,threshold,show 1+(q-1)=q by omega] using h

/-- If q is the cyclic order, the chosen fractional vector is nonzero as
well as satisfying every coordinate shrink inequality. -/
theorem goodMultiplier_shrink {q : Nat} (slopes : List Nat) (hq : 2≤q)
    (p : 0<slopes.length)
    (order : ∀ t, (∀ a ∈ slopes, a*t%q=0) → q∣t) :
    let t := (goodMultiplier q slopes hq).index
    (∃ a ∈ slopes, a*t%q≠0) ∧
      ∀ a ∈ slopes, (4*slopes.length)*(a*t%q)+q≤(4*slopes.length)*q := by
  obtain ⟨pos,lt,good⟩ := goodMultiplier_correct q slopes hq
  constructor
  · by_contra! z
    have dvd := order _ z
    have bound := Nat.le_of_dvd pos dvd
    omega
  · intro a ha
    exact (threshold_iff (by omega) p (Nat.mod_lt _ (by omega))).mp (good a ha)

theorem goodMultiplier_work {q K : Nat} (hq : 2≤q) (hm : q<2^K)
    (slopes : List Nat) (small : ∀ a ∈ slopes, a<2^K) :
    let s := goodMultiplier q slopes hq
    s.rounds≤K ∧ s.work≤
      6+6*K+K*(6+6*K+slopes.length*(2*((29+36*(2*K+1))*(2*(2*K+1)+1))+5)) := by
  have b := seek_bounds (lo:=1) (n:=q-1) (h:=threshold q slopes.length) (by omega : 0<q)
    (by omega) hm slopes small K (by omega)
  have cost := natural_work_of_lt_pow (q-1) (4*slopes.length) K (by omega)
  dsimp only [goodMultiplier,threshold] at b ⊢
  constructor <;> omega

end Multiflow.Algorithm.ArithmeticDivision
