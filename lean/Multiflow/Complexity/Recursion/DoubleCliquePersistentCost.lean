import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Weighted amortization of the optimized unit-graph recursion. A failed
probe consumes an unresolved candidate; a local edit may expose new ones;
only the smaller bridge shore restarts and it may be solved twice.
One unit of local work represents one bounded solve on the current graph,
with its polylogarithmic factor suppressed. -/
namespace Multiflow.DoubleClique.PersistentCost

def query (s : ℕ) := s^2 * (s.sqrt + 1)
def full (s : ℕ) := s * query s
def potential (C s pending : ℕ) := C * full s + pending * query s

theorem query_mono {a s : ℕ} (h : a ≤ s) : query a ≤ query s :=
  Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1)

private theorem query_four {a s : ℕ} (h : 2*a ≤ s) : 4 * query a ≤ query s := by
  have hs : a ≤ s := by omega
  calc
    _ = (2*a)^2 * (a.sqrt + 1) := by unfold query; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt hs) 1)

/-- All cuts and restarts can be charged without real powers. The first term
pays for work at the parent, the second pays for the retained larger shore,
and the last covers two smaller solves with two fresh lists of candidates. -/
theorem bridge_budget {s a b lost : ℕ} (small : a ≤ b) (fits : a + b + lost ≤ s) :
    lost * query s + full b + 4 * full a ≤ full s := by
  have a4 := query_four (a := a) (s := s) (by omega)
  have bm := query_mono (a := b) (s := s) (by omega)
  calc
    _ ≤ lost * query s + b * query s + a * query s := by
      unfold full
      have h := Nat.mul_le_mul_left a a4
      have h' := Nat.mul_le_mul_left b bm
      nlinarith only [h, h']
    _ = (a+b+lost)*query s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ fits

theorem edit_budget {s t lost : ℕ} (fits : t + lost ≤ s) :
    lost * query s + full t ≤ full s := by
  simpa [full,query] using bridge_budget (a := 0) (b := t) (s := s) (lost := lost)
    (Nat.zero_le _) (by omega)

/-- The indices are current physical size, remaining untested candidates,
and the sum of local operation charges. The parameter C bounds local work
per removed size unit and the number of newly exposed candidates together.
A bridge keeps the larger shore's records and starts both small runs fresh. -/
inductive Schedule (C : ℕ) : ℕ → ℕ → ℕ → Prop
  | leaf {s u w} (cost : w ≤ C*full s) : Schedule C s u w
  | probe {s u w} (next : Schedule C s u w) : Schedule C s (u+1) (query s+w)
  | edit {s t d u exposed ops w} (fits : t+d ≤ s) (edit : ops+exposed ≤ C*d)
      (child : Schedule C t (u+exposed) w) : Schedule C s u (ops*query s+w)
  | separate {s a b ua ub wa wb} (fits : a+b ≤ s)
      (left : Schedule C a ua wa) (right : Schedule C b ub wb) :
      Schedule C s (ua+ub) (wa+wb)
  | bridge {s a b d u exposed reset₁ reset₂ ops w₁ w₂ wb}
      (small : a ≤ b) (fits : a+b+d ≤ s) (edit : ops+exposed ≤ C*d)
      (first : reset₁ ≤ C*a) (retry : reset₂ ≤ C*a)
      (one : Schedule C a reset₁ w₁) (two : Schedule C a reset₂ w₂)
      (large : Schedule C b (u+exposed) wb) :
      Schedule C s u (ops*query s+w₁+w₂+wb)

theorem schedule_bound {C s u w : ℕ} (h : Schedule C s u w) : w ≤ potential C s u := by
  induction h with
  | leaf cost => exact cost.trans (Nat.le_add_right _ _)
  | probe _ ih => unfold potential at *; rw [Nat.add_mul, Nat.one_mul]; omega
  | @edit s t d u e ops w fits change _ ih =>
    have m := query_mono (a:=t) (s:=s) (by omega)
    have p := Nat.mul_le_mul_left C (edit_budget fits)
    have q := Nat.mul_le_mul_right (query s) change
    have r := Nat.mul_le_mul_left (u+e) m
    unfold potential at *
    nlinarith only [ih,p,q,r]
  | @separate s a b ua ub wa wb fits _ _ l r =>
    have ma := query_mono (a:=a) (s:=s) (by omega)
    have mb := query_mono (a:=b) (s:=s) (by omega)
    have total : full a + full b ≤ full s := by
      have la := Nat.mul_le_mul_left a ma
      have lb := Nat.mul_le_mul_left b mb
      have ls := Nat.mul_le_mul_right (query s) fits
      unfold full
      nlinarith only [la,lb,ls]
    have p := Nat.mul_le_mul_left C total
    have q := Nat.mul_le_mul_left ua ma
    have r' := Nat.mul_le_mul_left ub mb
    unfold potential at *
    nlinarith only [l,r,p,q,r']
  | @bridge s a b d u e r₁ r₂ ops w₁ w₂ wb small fits change first retry _ _ _ i₁ i₂ ib =>
    have p := Nat.mul_le_mul_left C (bridge_budget small fits)
    have m := query_mono (a:=b) (s:=s) (by omega)
    have q := Nat.mul_le_mul_left (u+e) m
    have x := Nat.mul_le_mul_right (query s) change
    have y := Nat.mul_le_mul_right (query a) first
    have z := Nat.mul_le_mul_right (query a) retry
    unfold potential at *
    simp only [full] at p i₁ i₂ ib ⊢
    nlinarith only [p,q,x,y,z,i₁,i₂,ib]

/-- If at most C*s candidates are initially present, weighted local work
is bounded by 2*C*s^3*(sqrt(s)+1). -/
theorem initial_bound {C s u w : ℕ} (start : u ≤ C*s) (h : Schedule C s u w) :
    w ≤ 2*C*s^3*(s.sqrt+1) := by
  have p := schedule_bound h
  have q := Nat.mul_le_mul_right (query s) start
  unfold potential full query at *
  nlinarith only [p,q]


/-- Add the costs of the nonzero generators. The normalization backend supplies
their common size bound S; at most m positive multiplicities are solved. -/
theorem generators_bound {C S m : ℕ} (runs : List (ℕ × ℕ × ℕ))
    (many : runs.length ≤ m)
    (valid : ∀ r ∈ runs, r.1 ≤ S ∧ r.2.1 ≤ C*r.1 ∧ Schedule C r.1 r.2.1 r.2.2) :
    (runs.map fun r => r.2.2).sum ≤ m * (2*C*S^3*(S.sqrt+1)) := by
  have row (r) (hr : r ∈ runs) : r.2.2 ≤ 2*C*S^3*(S.sqrt+1) := by
    obtain ⟨size, start, work⟩ := valid r hr
    exact (initial_bound start work).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3))
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt size) 1))
  have sum (xs : List (ℕ × ℕ × ℕ)) (B : ℕ)
      (each : ∀ r ∈ xs, r.2.2 ≤ B) : (xs.map fun r => r.2.2).sum ≤ xs.length * B := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
        have a := each r List.mem_cons_self
        have b := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
        simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
          using Nat.add_le_add a b
  exact (sum runs _ row).trans (Nat.mul_le_mul_right _ many)

end Multiflow.DoubleClique.PersistentCost
