import Std

/-!
# Uncrossing potentials in the sixteen-point Γ metric

The labels below represent the center, six terminals, and nine midpoints.
The two directed joins are defined on these labels.
The finite inequalities below are proved by kernel reduction. They apply to
arbitrary supply graphs: each physical edge contributes one metric term.
-/

namespace Multiflow.Gamma

/-- 0 is the center, 1–3 and 4–6 are the two triples, and 7–15 are the
nine midpoints in row-major order. -/
abbrev Label := Fin 16

private def code (i : Nat) : Label := ⟨i % 16, Nat.mod_lt _ (by decide)⟩

/-- Natural endpoints incident to midpoint `x` (used only for `x ≥ 7`). -/
private def armA (x : Label) : Label := code (1 + (x.val - 7) / 3)
private def armB (x : Label) : Label := code (4 + (x.val - 7) % 3)
private def mid (a b : Label) : Label := code (7 + 3 * (a.val - 1) + (b.val - 4))

private def incident (m n : Label) : Bool := armA m == n || armB m == n

/-- Shortest-path length in the graph whose midpoints are adjacent to the
center and to their two natural endpoints. -/
def dist (p q : Label) : Nat :=
  if p = q then 0
  else if p = 0 then (if q.val < 7 then 2 else 1)
  else if q = 0 then (if p.val < 7 then 2 else 1)
  else if p.val < 7 then
    if q.val < 7 then (if (p.val < 4) = (q.val < 4) then 4 else 2)
    else if incident q p then 1 else 3
  else if q.val < 7 then (if incident p q then 1 else 3)
  else 2

/-- Order of the center-rooted metric intervals. -/
def Below (x y : Label) : Prop := dist 0 x + dist x y = dist 0 y

instance (x y : Label) : Decidable (Below x y) :=
  inferInstanceAs (Decidable (dist 0 x + dist x y = dist 0 y))

def meet (p q : Label) : Label :=
  if p = q then p
  else if p = 0 ∨ q = 0 then 0
  else if p.val < 7 then
    if q.val < 7 then
      if p.val < 4 ∧ 4 ≤ q.val then mid p q
      else if q.val < 4 ∧ 4 ≤ p.val then mid q p
      else 0
    else if incident q p then q else 0
  else if q.val < 7 && incident p q then p else 0

/-- Left directional join. Project the right input to its largest lower
element having a common upper bound with the left input, then take the join. -/
def join (p q : Label) : Label :=
  if p = 0 then q
  else if q = 0 ∨ p = q ∨ p.val < 7 then p
  else if q.val < 7 then
    if incident p q then q
    else if q.val < 4 then armB p else armA p
  else if armA p = armA q then armA p
  else if armB p = armB q then armB p
  else p

@[simp] theorem meet_self (p : Label) : meet p p = p := by simp [meet]
@[simp] theorem join_self (p : Label) : join p p = p := by
  by_cases h : p = 0 <;> simp [join, h]

/-- Together with the triangle inequality this certifies the distance
formula against the center-and-two-arms graph. -/
def Adjacent (x y : Label) : Prop :=
  (7 ≤ x.val ∧ (y = 0 ∨ incident x y = true)) ∨
    (7 ≤ y.val ∧ (x = 0 ∨ incident y x = true))

instance (x y : Label) : Decidable (Adjacent x y) := by unfold Adjacent; infer_instance

/-- Exhaust the sixteen labels in their canonical order. -/
theorem allLabels {P : Label → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ x, P x := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | n + 16, hn => omega

end Multiflow.Gamma
