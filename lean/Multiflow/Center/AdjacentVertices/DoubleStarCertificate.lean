import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

/-! A certificate for an exterior-price contradiction. Two previously proved
upper bounds pay for a meet (twice) and two directed joins. The checker merges
coincident outputs before rounding an upper bound to the parity of its row. -/
namespace Multiflow.DoubleClique.DoubleStar.Certificate

variable {R T : Type*} [DecidableEq R]

/-- All numerical data used by the checker. A lower-bound test specifies a
single local choice of capacities and labels. -/
structure Rules (R T : Type*) where
  seeds : List (R × ℤ)
  lower : R → T → ℤ
  testOK : R → T → Bool
  parity : R → ℤ
  meet : R → R → R
  join : R → R → R

/-- The exact requirements on the physical exterior price that a trace uses.
The row predicate restricts lower and parity tests to the correct arity. -/
structure Satisfies (rules : Rules R T) (price : R → ℤ) (valid : R → Prop) : Prop where
  seed : ∀ z ∈ rules.seeds, valid z.1 ∧ price z.1 ≤ z.2
  lower : ∀ x, valid x → ∀ t, rules.testOK x t = true → rules.lower x t ≤ price x
  parity : ∀ x, valid x → (price x - rules.parity x) % 2 = 0
  closed : ∀ x y, valid x → valid y →
    valid (rules.meet x y) ∧ valid (rules.join x y) ∧ valid (rules.join y x)
  uncross : ∀ x y, valid x → valid y →
    2*price (rules.meet x y) + price (rules.join x y) + price (rules.join y x)
      ≤ 2*(price x + price y)

/-- Indices refer to the current stack of upper bounds, with its latest
derived bound first. Slots 0,1,2 select the meet and the two directed joins.
Slot 3 tests whether the combined lower bounds already exceed the budget. -/
inductive Step (T : Type*) where
  | below (i : ℕ) (test : T)
  | combine (i j : ℕ) (a b c : T) (slot : ℕ)

private def multiplicity (x m l r : R) : ℤ :=
  (if m=x then 2 else 0) + (if l=x then 1 else 0) + (if r=x then 1 else 0)

private theorem positive (x m l r : R) (hit : x=m ∨ x=l ∨ x=r) : 0 < multiplicity x m l r := by
  rcases hit with rfl | rfl | rfl <;> simp only [multiplicity,if_true] <;> split_ifs <;> omega

private def rest (x m l r : R) (a b c : ℤ) : ℤ :=
  (if m=x then 0 else 2*a) + (if l=x then 0 else b) + (if r=x then 0 else c)

private def cap (p : ℤ) (x m l r : R) (a b c budget : ℤ) : ℤ :=
  let q := (budget - rest x m l r a b c) / multiplicity x m l r
  q - (q-p) % 2

private theorem cap_sound (h : R → ℤ) (x m l r : R) (p a b c budget : ℤ)
    (pos : 0 < multiplicity x m l r) (grid : (h x-p)%2=0)
    (hm : a≤h m) (hl : b≤h l) (hr : c≤h r)
    (sum : 2*h m+h l+h r≤budget) : h x ≤ cap p x m l r a b c budget := by
  have collected : h x * multiplicity x m l r ≤ budget-rest x m l r a b c := by
    by_cases h₁ : m=x <;> by_cases h₂ : l=x <;> by_cases h₃ : r=x <;>
      simp_all [multiplicity,rest] <;> omega
  have q := (Int.le_ediv_iff_mul_le pos).2 collected
  dsimp only [cap]
  omega

private def eval (rules : Rules R T) : List (Step T) → List (R × ℤ) → Bool
  | [],_ => false
  | .below i test :: _,stack =>
    match stack[i]? with
    | none => false
    | some (x,u) => rules.testOK x test && decide (u < rules.lower x test)
  | .combine i j ta tb tc slot :: ts,stack =>
    match stack[i]?, stack[j]? with
    | some (x,u), some (y,v) =>
      let m := rules.meet x y
      let l := rules.join x y
      let r := rules.join y x
      let a := rules.lower m ta
      let b := rules.lower l tb
      let c := rules.lower r tc
      let budget := 2*(u+v)
      if !(rules.testOK m ta && rules.testOK l tb && rules.testOK r tc) then false
      else if slot = 3 then decide (budget < 2*a+b+c)
      else
        let z := if slot=0 then m else if slot=1 then l else r
        eval rules ts ((z,cap (rules.parity z) z m l r a b c budget) :: stack)
    | _,_ => false

def check (rules : Rules R T) (steps : List (Step T)) : Bool :=
  eval rules steps rules.seeds

omit [DecidableEq R] in
private theorem valid_get {P : R × ℤ → Prop} {xs : List (R × ℤ)} (ok : ∀ z∈xs,P z)
    {i : ℕ} {z : R × ℤ} (eq : xs[i]? = some z) : P z :=
  ok z (List.mem_of_getElem? eq)

theorem sound (rules : Rules R T) (steps : List (Step T)) (h : R → ℤ) (valid : R → Prop)
    (model : Satisfies rules h valid) : check rules steps = false := by
  have run (ts : List (Step T)) (stack : List (R × ℤ))
      (ok : ∀ z ∈ stack, valid z.1 ∧ h z.1 ≤ z.2) : eval rules ts stack = false := by
    induction ts generalizing stack with
    | nil => rfl
    | cons s ts ih =>
      cases s with
      | below i t =>
        cases eq : stack[i]? with
        | none => simp [eval,eq]
        | some z =>
          rcases z with ⟨x,u⟩
          obtain ⟨vx,hu⟩ := valid_get ok eq
          cases ht : rules.testOK x t with
          | false => simp [eval,eq,ht]
          | true =>
            have bound := (model.lower x vx t ht).trans hu
            simp [eval,eq,ht,not_lt_of_ge bound]
      | combine i j ta tb tc slot =>
        cases e₁ : stack[i]? with
        | none => simp [eval,e₁]
        | some p =>
          rcases p with ⟨x,u⟩
          cases e₂ : stack[j]? with
          | none => simp [eval,e₁,e₂]
          | some q =>
            rcases q with ⟨y,v⟩
            obtain ⟨vx,ux⟩ := valid_get ok e₁
            obtain ⟨vy,uy⟩ := valid_get ok e₂
            dsimp only at vx ux vy uy
            obtain ⟨vm,vl,vr⟩ := model.closed x y vx vy
            by_cases tests : rules.testOK (rules.meet x y) ta && rules.testOK (rules.join x y) tb && rules.testOK (rules.join y x) tc
            case neg => simp [eval,e₁,e₂,tests]
            simp only [Bool.and_eq_true] at tests
            have hm := model.lower _ vm ta tests.1.1
            have hl := model.lower _ vl tb tests.1.2
            have hr := model.lower _ vr tc tests.2
            have bound := (model.uncross x y vx vy).trans (show 2*(h x+h y) ≤ 2*(u+v) by omega)
            simp only [eval,e₁,e₂,tests.1.1,tests.1.2,tests.2,Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
            split
            · exact decide_eq_false (by omega)
            · apply ih
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · dsimp only
                split_ifs <;> first
                  | exact ⟨vm,cap_sound h _ _ _ _ _ _ _ _ _ (positive _ _ _ _ (Or.inl rfl)) (model.parity _ vm) hm hl hr bound⟩
                  | exact ⟨vl,cap_sound h _ _ _ _ _ _ _ _ _ (positive _ _ _ _ (Or.inr (Or.inl rfl))) (model.parity _ vl) hm hl hr bound⟩
                  | exact ⟨vr,cap_sound h _ _ _ _ _ _ _ _ _ (positive _ _ _ _ (Or.inr (Or.inr rfl))) (model.parity _ vr) hm hl hr bound⟩
              · exact ok _ hz
  exact run steps rules.seeds model.seed

end Multiflow.DoubleClique.DoubleStar.Certificate
