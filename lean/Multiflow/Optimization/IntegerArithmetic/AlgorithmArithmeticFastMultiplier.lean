import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDyadicBlocks
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorBlock
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionEstimatedMultiplier

/-! A multiplier computed by dyadic bisection with cached slope products.
Exact division and remainders in the reference evaluator are proof-only. -/
namespace Multiflow.Algorithm.ArithmeticDivision.FastMultiplier
open Multiflow.AlgorithmArithmeticCG (Work)
open DyadicCache
open private room from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionEstimatedMultiplier
variable {p q : ℕ} {a : Fin p→ℕ}

/-- Find the depth by doubling a positive length and testing the limit. -/
private def depth (limit b : ℕ) (hb : 0<b) : Work ℕ :=
  let next := b+b
  if limit<next then ⟨0,2⟩ else
    let z := depth limit next (by omega)
    ⟨z.value+1,z.ops+3⟩
termination_by limit+1-b
decreasing_by omega

private theorem depth_spec (k limit b : ℕ) (hb : 0<b) (low : 2^k*b≤limit)
    (high : limit<2^(k+1)*b) :
    (depth limit b hb).value=k ∧ (depth limit b hb).ops=3*k+2 := by
  induction k generalizing b with
  | zero =>
    rw [depth,if_pos (by simpa [two_mul] using high : limit < b+b)];decide
  | succ k ih =>
    have lo : 2^k*(b+b)≤limit := (show 2^k*(b+b)=2^(k+1)*b by rw [pow_succ];ring).le.trans low
    have hi : limit<2^(k+1)*(b+b) := high.trans_eq (by rw [pow_succ _ (k+1)];ring)
    have mid : b+b≤limit := le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)) lo
    obtain ⟨v,c⟩ := ih (b+b) (by omega) lo hi
    rw [depth,if_neg (by omega : ¬limit<b+b)]
    change (depth limit (b+b) _).value+1=k+1 ∧ (depth limit (b+b) _).ops+3=3*(k+1)+2
    omega

private def total (f : Fin p→Work ℚ) : List (Fin p) → Work ℚ
  | [] => ⟨0,0⟩
  | i::is =>
    let v := f i
    let t := total f is
    ⟨v.value+t.value,v.ops+t.ops+1⟩

private theorem total_cost (xs : List (Fin p)) (f : Fin p→Work ℚ) (one : ℕ)
    (paid : ∀ i,(f i).ops≤one) : (total f xs).ops≤xs.length*(one+1) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [total,List.length_cons,Nat.succ_mul];have := paid i;omega

private theorem total_agree (xs : List (Fin p)) (f g : Fin p→Work ℚ)
    (agree : ∀ i,(f i).value=(g i).value) : (total f xs).value=(total g xs).value := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total,agree,ih]

private def estimate (small : ∀ i,a i<q) (h E : ℕ) (th : h≤q) : DyadicCache.Estimate a q :=
  fun b _ origin =>
    total (fun i =>
      let prod := b.products.data[i]
      let z := FastFloor.blockBad q (a i) b.len origin.data[i] prod.1 prod.2 h E
        (small i) (origin.small i) (b.products.small i) (b.products.equation i) th
      ⟨z.value,z.work⟩) (List.finRange p)

private theorem estimate_work (small : ∀ i,a i<q) (h E : ℕ) (th : h≤q) (pos : 0<E)
    (b : Block a q) (lo) (o : Origin a q lo) :
    (estimate small h E th b lo o).ops ≤ p*(10000*(1+Nat.clog 2 (3*E))^2+1) := by
  unfold estimate
  apply (total_cost _ _ _ ?_).trans_eq (by rw [List.length_finRange])
  intro i
  exact FastFloor.blockBad_work q (a i) b.len o.data[i] b.products.data[i].1 b.products.data[i].2 h E
    (small i) (o.small i) (b.products.small i) (b.products.equation i) th pos

private def refRow (small : ∀ i,a i<q) (h E : ℕ) (th : h≤q) (lo n : ℕ) (i : Fin p) : Work ℚ :=
  let hq := Nat.zero_lt_of_lt (small i)
  let z := FastFloor.blockBad q (a i) n (a i*lo%q) (a i*n/q) (a i*n%q) h E
    (small i) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.div_add_mod ..).symm th
  ⟨z.value,0⟩

private theorem agree (small : ∀ i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q)
    (lo) (o : Origin a q lo) :
    (estimate small h E th b lo o).value = (total (refRow small h E th lo b.len) (List.finRange p)).value := by
  apply total_agree
  intro i
  have quot : a i*b.len/q=b.products.data[i].1 := by
    rw [b.products.equation,Nat.mul_add_div (Nat.zero_lt_of_lt (small i)),
      Nat.div_eq_of_lt (b.products.small i),Nat.add_zero]
  have rem : a i*b.len%q=b.products.data[i].2 := by
    rw [b.products.equation,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (b.products.small i)]
  dsimp only [refRow]
  congr 2 <;> first | exact quot.symm | exact rem.symm | exact (o.equation i).symm

private theorem ref_error (small : ∀ i,a i<q) (h E : ℕ) (th : h≤q) (pos : 0<E) (hq : 0<q)
    (lo n : ℕ) (xs : List (Fin p)) :
    |(total (refRow small h E th lo n) xs).value-((counts lo n q h hq (xs.map a)).value:ℚ)| ≤
      (n:ℚ)*(2*(xs.length:ℚ)/(E:ℚ)) := by
  induction xs with
  | nil => simp [total,counts]
  | cons i xs ih =>
    simp only [total,List.map_cons,counts,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_sub_add_comm]
    have row := FastFloor.blockBad_error q (a i) n (a i*lo%q) (a i*n/q) (a i*n%q) h E
      (small i) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.div_add_mod ..).symm th lo rfl pos
    exact (abs_add_le ..).trans ((add_le_add row ih).trans_eq (by ring))

def precision (p k : ℕ) := 32*(p+1)*(k+1)

private def entries (v : Vector ℕ p) (i : Fin p) := v[i]

private theorem entries_ofFn (a : Fin p→ℕ) : entries (Vector.ofFn a)=a :=
  funext (fun i => Vector.getElem_ofFn i.isLt)

private def cached (q : ℕ) (a : Fin p→ℕ) (small : ∀ i,a i<q) : Work ℕ :=
  let limit := q-1
  let k := depth limit 1 (by decide)
  let div := natural limit (4*p)
  let h := q-div.quot
  let E := precision p k.value
  let out := search small (estimate small h E (Nat.sub_le ..)) k.value
  ⟨out.value,k.ops+div.work+7+out.ops⟩

/-- The only numerical inputs are the order and reduced slope coordinates. -/
def run (q : ℕ) (_hq : 2≤q) (a : Fin p→ℕ) (small : ∀ i,a i<q) : Work ℕ :=
  let data := Vector.ofFn a
  cached q (entries data) (fun i => (entries_ofFn a).symm ▸ small i)

private theorem run_eq (q : ℕ) (hq : 2≤q) (a : Fin p→ℕ) (small : ∀ i,a i<q) :
    run q hq a small = cached q a small := by
  have eq (b : Fin p→ℕ) (sb : ∀ i,b i<q) (e : b=a) : cached q b sb=cached q a small := by
    subst b; rfl
  exact eq _ _ (entries_ofFn a)

private theorem depth_at (q : ℕ) (hq : 2≤q) :
    let k := (q-1).log2
    2^k≤q-1 ∧ q-1<2*2^k ∧ (depth (q-1) 1 (by decide)).value=k ∧
      (depth (q-1) 1 (by decide)).ops=3*k+2 := by
  let k := (q-1).log2
  have low : 2^k≤q-1 := by dsimp [k];rw [Nat.log2_eq_log_two];exact Nat.pow_log_le_self _ (by omega)
  have high : q-1<2^(k+1) := by dsimp [k];rw [Nat.log2_eq_log_two];exact Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨low,by rwa [pow_succ,Nat.mul_comm] at high,depth_spec k (q-1) 1 (by decide) (by simpa using low) (by simpa using high)⟩

theorem run_spec (q : ℕ) (hq : 2≤q) (a : Fin p→ℕ) (small : ∀ i,a i<q) :
    let t := (run q hq a small).value
    0<t ∧ t<q ∧ ∀ i, (a i*t)%q < threshold q p := by
  let k := (q-1).log2
  let h := threshold q p
  let E := precision p k
  let xs := (List.finRange p).map a
  have len : xs.length=p := by simp [xs]
  have th : h≤q := Nat.sub_le ..
  have pos : 0<E := by dsimp [E,precision];positivity
  have hp : 0<q := by omega
  let ref := fun lo n => total (refRow small h E th lo n) (List.finRange p)
  obtain ⟨low,high,dk,_⟩ := depth_at q hq
  have error (lo n) : |(ref lo n).value-((counts lo n q h hp xs).value:ℚ)| ≤ (n:ℚ)*(2*(p:ℚ)/(E:ℚ)) := by
    simpa only [List.length_finRange] using ref_error small h E th pos hp lo n (List.finRange p)
  have space := room q k hq low high xs
  rw [len] at space
  obtain ⟨p1,p2,test⟩ := DyadicSeek.correct q h k hp th xs ref (2*(p:ℚ)/(E:ℚ)) error space
  have selected := search_value small (estimate small h E th) ref (agree small h E th) k
  have key : (run q hq a small).value=(DyadicSeek.select ref k).value := by
    simpa only [run_eq,cached,dk] using selected
  rw [key]
  exact ⟨p1,p2.trans_lt (by change 2^k≤q-1 at low;omega),
    fun i => test (a i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)⟩

/-- Includes depth initialization, the threshold division, the precision
calculation, and both cached estimates at every dyadic level. -/
theorem run_work (q : ℕ) (hq : 2≤q) (a : Fin p→ℕ) (small : ∀ i,a i<q) :
    let k := (q-1).log2
    let E := precision p k
    (run q hq a small).ops ≤ 20100*(k+1)*(p+1)*(1+Nat.clog 2 (3*E))^2 := by
  let k := (q-1).log2
  let h := threshold q p
  let E := precision p k
  let L := (1+Nat.clog 2 (3*E))^2
  have th : h≤q := Nat.sub_le ..
  have pos : 0<E := by dsimp [E,precision];positivity
  obtain ⟨_,hi,dk,dc⟩ := depth_at q hq
  have div := natural_work_of_lt_pow (q-1) (4*p) (k+1) (by rwa [pow_succ,Nat.mul_comm])
  have paid := search_work small (estimate small h E th) (p*(10000*L+1)) (estimate_work small h E th pos) k
  have rt : (run q hq a small).ops ≤ (3*k+2)+(2+6*(k+1))+7+k*(2*(p*(10000*L+1))+9*p+4) := by
    simpa only [run_eq,cached,dk,dc] using
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (le_refl (3*k+2)) div) 7) paid
  have l1 : 1≤L := Nat.one_le_pow _ _ (by omega)
  have m0 := Nat.mul_le_mul_left (k*p) l1
  have m1 := Nat.mul_le_mul_left k l1
  apply rt.trans
  change _≤20100*(k+1)*(p+1)*L
  nlinarith only [l1,m0,m1,Nat.zero_le p,Nat.zero_le (p*L),Nat.zero_le (k*p*L)]

theorem run_work_of_lt_pow (q : ℕ) (hq : 2≤q) (a : Fin p→ℕ) (small : ∀ i,a i<q)
    (K : ℕ) (bits : q<2^K) :
    (run q hq a small).ops ≤ 20100*(K+1)*(p+1)*(1+Nat.clog 2 (3*precision p K))^2 := by
  let k := (q-1).log2
  have kk : k≤K := by
    dsimp [k]; rw [Nat.log2_eq_log_two]
    exact ((Nat.lt_pow_iff_log_lt (by decide) (by omega : q-1≠0)).1 ((Nat.sub_le q 1).trans_lt bits)).le
  have mono : precision p k≤precision p K := Nat.mul_le_mul_left _ (Nat.add_le_add_right kk 1)
  apply (run_work q hq a small).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_right (p+1) (Nat.mul_le_mul_left 20100 (Nat.add_le_add_right kk 1)))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 3 mono)) 1) 2)

end Multiflow.Algorithm.ArithmeticDivision.FastMultiplier
