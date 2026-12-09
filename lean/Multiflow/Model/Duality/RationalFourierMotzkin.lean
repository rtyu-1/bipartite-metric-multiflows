import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Rational Fourier–Motzkin elimination. A row represents a weak affine
inequality. Eliminating one coordinate retains its zero-coefficient rows
and combines each lower bound with every upper bound. -/
namespace Multiflow.RationalFourierMotzkin

structure Row (d : ℕ) where
  coeff : Fin d → ℚ
  constant : ℚ

def Row.value (r : Row d) (x : Fin d → ℚ) := r.constant + ∑ i, r.coeff i * x i

private def tail (r : Row (d+1)) : Row d := ⟨fun i => r.coeff i.succ,r.constant⟩

private def mixed (p q : Row (d+1)) : Row d :=
  ⟨fun i => p.coeff 0 * q.coeff i.succ - q.coeff 0 * p.coeff i.succ,
    p.coeff 0 * q.constant - q.coeff 0 * p.constant⟩

private theorem value_cons (r : Row (d+1)) (x : ℚ) (y : Fin d → ℚ) :
    r.value (Fin.cons x y) = r.coeff 0 * x + (tail r).value y := by
  simp only [Row.value,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,tail]
  ring

private theorem value_mix (p q : Row (d+1)) (y : Fin d → ℚ) :
    (mixed p q).value y = p.coeff 0 * (tail q).value y - q.coeff 0 * (tail p).value y := by
  unfold Row.value mixed tail
  simp only [sub_mul,Finset.sum_sub_distrib,mul_add,Finset.mul_sum,mul_assoc]
  ring

private def project (rs : List (Row (d+1))) : List (Row d) :=
  ((rs.filter (fun r => r.coeff 0 = 0)).map tail) ++
  (rs.filter (fun p => 0 < p.coeff 0)).flatMap (fun p =>
    (rs.filter (fun q => q.coeff 0 < 0)).map (mixed p))

private def cut (r : Row (d+1)) (y : Fin d → ℚ) := -(tail r).value y / r.coeff 0

private theorem valid_project (rs : List (Row (d+1))) (x : ℚ) (y : Fin d → ℚ)
    (ok : ∀ r∈rs, 0 ≤ r.value (Fin.cons x y)) : ∀ a ∈ project rs, 0 ≤ a.value y := by
  intro a ha
  rcases List.mem_append.mp ha with z | cross
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp z
    obtain ⟨hr,zero⟩ := List.mem_filter.mp mem
    have hz : r.coeff 0=0 := of_decide_eq_true zero
    simpa [value_cons,hz] using ok r hr
  · obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp cross
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hp,lo⟩ := List.mem_filter.mp hp
    obtain ⟨hq,hi⟩ := List.mem_filter.mp hq
    have low : 0 < p.coeff 0 := of_decide_eq_true lo
    have high : q.coeff 0 < 0 := of_decide_eq_true hi
    have px := ok p hp
    have qx := ok q hq
    rw [value_cons] at px qx
    rw [value_mix]
    nlinarith only [mul_nonneg low.le qx,mul_nonneg (neg_nonneg.mpr high.le) px]

private def boundary (lo hi : List ℚ) : ℚ :=
  if h : lo.toFinset.Nonempty then lo.toFinset.max' h
  else if k : hi.toFinset.Nonempty then hi.toFinset.min' k else 0

private theorem at_boundary (lo hi : List ℚ) (cmp : ∀ a∈lo, ∀ b∈hi, a≤b) :
    (∀ a∈lo, a ≤ boundary lo hi) ∧ (∀ b∈hi, boundary lo hi ≤ b) := by
  unfold boundary
  split
  · rename_i h
    exact ⟨fun a ha => Finset.le_max' _ _ (List.mem_toFinset.mpr ha),
      fun b hb => cmp _ (List.mem_toFinset.mp (Finset.max'_mem _ h)) b hb⟩
  · rename_i h
    have no (a : ℚ) (ha : a∈lo) : False := h ⟨a,List.mem_toFinset.mpr ha⟩
    split
    · exact ⟨fun a ha => (no a ha).elim,fun b hb => Finset.min'_le _ _ (List.mem_toFinset.mpr hb)⟩
    · rename_i k
      exact ⟨fun a ha => (no a ha).elim,fun b hb => (k ⟨b,List.mem_toFinset.mpr hb⟩).elim⟩

private def lower (rs : List (Row (d+1))) (y : Fin d → ℚ) :=
  (rs.filter (fun p => 0 < p.coeff 0)).map (cut · y)

private def upper (rs : List (Row (d+1))) (y : Fin d → ℚ) :=
  (rs.filter (fun p => p.coeff 0 < 0)).map (cut · y)

private def restore (rs : List (Row (d+1))) (y : Fin d → ℚ) : Fin (d+1) → ℚ :=
  Fin.cons (boundary (lower rs y) (upper rs y)) y

private theorem valid_restore (rs : List (Row (d+1))) (y : Fin d → ℚ)
    (ok : ∀ a ∈ project rs, 0 ≤ a.value y) : ∀ r ∈ rs, 0 ≤ r.value (restore rs y) := by
  have bounds := at_boundary (lower rs y) (upper rs y) (by
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hp,lo⟩ := List.mem_filter.mp hp
    obtain ⟨hq,hi⟩ := List.mem_filter.mp hq
    have low : 0 < p.coeff 0 := of_decide_eq_true lo
    have high : q.coeff 0 < 0 := of_decide_eq_true hi
    have hh := ok (mixed p q) (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨p,List.mem_filter.mpr ⟨hp,lo⟩,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,hi⟩,rfl⟩⟩))
    rw [value_mix] at hh
    unfold cut
    rw [le_div_iff_of_neg high,div_mul_eq_mul_div,le_div_iff₀ low]
    linarith only [hh])
  intro r hr
  rw [restore,value_cons]
  rcases lt_trichotomy (r.coeff 0) 0 with hi | hz | lo
  · have up := bounds.2 (cut r y) (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hi⟩,rfl⟩)
    have h := (le_div_iff_of_neg hi).mp up
    linarith only [h]
  · have h := ok (tail r) (List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hz⟩,rfl⟩))
    simpa [hz] using h
  · have low := bounds.1 (cut r y) (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true lo⟩,rfl⟩)
    have h := (div_le_iff₀ lo).mp low
    linarith only [h]

/-- A rational point in the polyhedron, computed by projection and
back-substitution. Empty systems and free coordinates are allowed. -/
def solve : {d : ℕ} → List (Row d) → Option (Fin d → ℚ)
  | 0, rs => if rs.all (fun r => 0 ≤ r.constant) then some (fun i => i.elim0) else none
  | _+1, rs => (solve (project rs)).map (restore rs)

theorem solve_sound (rs : List (Row d)) (x : Fin d → ℚ) (answer : solve rs = some x) :
    ∀ r ∈ rs, 0 ≤ r.value x := by
  induction d with
  | zero =>
    simp only [solve] at answer
    split at answer
    · rename_i h
      intro r hr
      simpa [Row.value] using (of_decide_eq_true (List.all_eq_true.mp h r hr) : 0 ≤ r.constant)
    · contradiction
  | succ d ih =>
    simp only [solve] at answer
    obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp answer
    exact valid_restore _ y (ih _ y found)

theorem solve_complete (rs : List (Row d)) (x : Fin d → ℚ) (ok : ∀ r ∈ rs, 0 ≤ r.value x) :
    (solve rs).isSome := by
  induction d with
  | zero =>
    have h : rs.all (fun r => decide (0 ≤ r.constant)) := List.all_eq_true.mpr (fun r hr =>
      decide_eq_true (by simpa [Row.value] using ok r hr))
    simp [solve,h]
  | succ d ih =>
    let y := Fin.tail x
    have eq : Fin.cons (x 0) y = x := Fin.cons_self_tail x
    have good := valid_project rs (x 0) y (eq.symm ▸ ok)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (ih (project rs) y good)
    simp [solve,hv]

def sat (rs : List (Row d)) : Bool := (solve rs).isSome

theorem sat_iff (rs : List (Row d)) :
    sat rs = true ↔ ∃ x : Fin d → ℚ, ∀ r ∈ rs, 0 ≤ r.value x := by
  constructor
  · intro h
    obtain ⟨x,answer⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,solve_sound rs x answer⟩
  · rintro ⟨x,ok⟩
    exact solve_complete rs x ok

end Multiflow.RationalFourierMotzkin
