import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorRun

/-! Cached dyadic input to both shifted floor sums at a bisection node. -/
namespace Multiflow.Algorithm.ArithmeticDivision.FastFloor
open Finset

private def initial (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) : State :=
  let sum := R+b
  if h : sum<q then
    ⟨n,q,a,b,Q,sum,slope,start,h,by omega⟩
  else
    ⟨n,q,a,b,Q+1,sum-q,slope,start,by dsimp [sum]; omega,by rw [Nat.mul_add,Nat.mul_one]; dsimp [sum] at *; omega⟩

private theorem initial_spec (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) :
    let s := initial q a n b Q R slope start rem product
    s.n=n ∧ s.M=q ∧ s.a=a ∧ s.b=b := by
  by_cases h : R+b<q <;> simp only [initial,h,↓reduceDIte,and_self] 

private theorem shift (n q a b k : ℕ) (hq : 0<q) :
    floorTotal n q a (q*k+b) = k*n+floorTotal n q a b := by
  have atIndex (i : ℕ) : (a*i+(q*k+b))/q = k+(a*i+b)/q := by
    rw [show a*i+(q*k+b) = q*k+(a*i+b) by omega,Nat.mul_add_div hq]
  simp [floorTotal,atIndex,Finset.sum_add_distrib,Nat.mul_comm k n]

private def startRun (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (E : ℕ) : Estimate :=
  let s := initial q a n b Q R slope start rem product
  let out := run n E s (initial_spec q a n b Q R slope start rem product).1.le
  ⟨out.value,out.work+4,out.calls⟩

private theorem startRun_error (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (E : ℕ) (pos : 0<E) :
    let z := (startRun q a n b Q R slope start rem product E).value-(floorTotal n q a b:ℚ)
    0≤z ∧ z≤(n:ℚ)/E := by
  let s := initial q a n b Q R slope start rem product
  obtain ⟨nn,mm,aa,bb⟩ := initial_spec q a n b Q R slope start rem product
  have law := (run n E s nn.le).error pos
  change 0 ≤ _ ∧ _ ≤ (n:ℚ)/E
  simpa only [show s.n=n from nn,show s.M=q from mm,show s.a=a from aa,show s.b=b from bb] using law

private theorem startRun_work (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (E : ℕ) :
    (startRun q a n b Q R slope start rem product E).work ≤ 1000*(1+Nat.clog 2 (3*E))^2 := by
  let s := initial q a n b Q R slope start rem product
  have nEq : s.n=n := (initial_spec q a n b Q R slope start rem product).1
  let out := run n E s nEq.le
  have max := out.trace.length_bound nEq.le
  have work := out.spent.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right max 1))
  change out.work+4≤_
  nlinarith only [work,Nat.zero_le (Nat.clog 2 (3*E)),Nat.zero_le ((Nat.clog 2 (3*E))^2)]

/-- The dyadic search stores `Q,R` for `a*n` and the starting residue `b`.
Both shifted intercepts need at most one carry. -/
def blockBad (q a n b Q R h E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (_th : h≤q) : Estimate :=
  let low := startRun q a n b Q R slope start rem product E
  let shifted := b+(q-h)
  if short : shifted<q then
    let high := startRun q a n shifted Q R slope short rem product E
    ⟨high.value-low.value,high.work+low.work+4,high.calls+low.calls⟩
  else
    let high := startRun q a n (shifted-q) Q R slope (by dsimp [shifted] at *; omega) rem product E
    ⟨(n:ℚ)+high.value-low.value,high.work+low.work+6,high.calls+low.calls⟩

theorem blockBad_work (q a n b Q R h E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (th : h≤q) (_pos : 0<E) :
    (blockBad q a n b Q R h E slope start rem product th).work ≤ 10000*(1+Nat.clog 2 (3*E))^2 := by
  have low := startRun_work q a n b Q R slope start rem product E
  unfold blockBad; dsimp only; split
  · rename_i short; have high := startRun_work q a n _ Q R slope short rem product E
    dsimp only; nlinarith only [low,high,Nat.zero_le (Nat.clog 2 (3*E)),Nat.zero_le ((Nat.clog 2 (3*E))^2)]
  · rename_i short; have high := startRun_work q a n (b+(q-h)-q) Q R slope (by omega) rem product E
    dsimp only; nlinarith only [low,high,Nat.zero_le (Nat.clog 2 (3*E)),Nat.zero_le ((Nat.clog 2 (3*E))^2)]

theorem blockBad_error (q a n b Q R h E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (product : a*n=q*Q+R) (th : h≤q) (lo : ℕ) (origin : a*lo%q=b) (pos : 0<E) :
    |(blockBad q a n b Q R h E slope start rem product th).value -
      ((countBad lo n q a h (Nat.zero_lt_of_lt slope)).value:ℚ)| ≤ 2*n/(E:ℚ) := by
  have hq := Nat.zero_lt_of_lt slope
  let k := a*lo/q
  have decomp : a*lo=q*k+b := by dsimp [k]; rw [←origin,Nat.div_add_mod]
  have mono : floorTotal n q a b ≤ floorTotal n q a (b+(q-h)) := by
    apply Finset.sum_le_sum; intro i _; apply Nat.div_le_div_right; omega
  have exactCount : ((countBad lo n q a h hq).value:ℚ) =
      (floorTotal n q a (b+(q-h)):ℚ) - (floorTotal n q a b:ℚ) := by
    simp only [countBad,floorSum_correct,decomp,Nat.add_assoc,shift _ _ _ _ k hq,Nat.add_sub_add_left,Nat.cast_sub mono]
  rw [exactCount,show 2*(n:ℚ)/E = 2*((n:ℚ)/E) by ring]
  have low := startRun_error q a n b Q R slope start rem product E pos
  have nn : 0≤(n:ℚ)/E := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold blockBad; dsimp only; split
  · rename_i short
    have high := startRun_error q a n _ Q R slope short rem product E pos
    exact abs_le.mpr ⟨by linarith only [high.1,low.2,nn],by linarith only [high.2,low.1,nn]⟩
  · rename_i short
    let b' := b+(q-h)-q
    have splitEq : b+(q-h)=q*1+b' := by dsimp [b']; omega
    have high := startRun_error q a n b' Q R slope (by dsimp [b'];omega) rem product E pos
    have adjust : floorTotal n q a (b+(q-h)) = n+floorTotal n q a b' := by rw [splitEq,shift _ _ _ _ 1 hq,one_mul]
    rw [adjust,Nat.cast_add]
    change |(n:ℚ)+_-_-(_+_-_)|≤_
    exact abs_le.mpr ⟨by linarith only [high.1,low.2,nn],by linarith only [high.2,low.1,nn]⟩

end Multiflow.Algorithm.ArithmeticDivision.FastFloor
