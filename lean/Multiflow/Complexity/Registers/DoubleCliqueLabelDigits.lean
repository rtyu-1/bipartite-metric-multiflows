import Std

/-! Decoding the root distances in the auxiliary value query of the free
double-clique algorithm. Digits are ordered from the largest place down.
The leading coefficient is the unperturbed objective. -/
namespace Multiflow.DoubleClique.LabelQuery

abbrev Digit := Fin 5

/-- Distances to the pinned roots are in {0,1,2,3,4}. -/
def leadingDigit (place amount : Nat) : Digit :=
  if amount < place then 0 else if amount < 2*place then 1 else
  if amount < 3*place then 2 else if amount < 4*place then 3 else 4

private theorem leadingDigit_exact (d : Digit) {place tail : Nat} (ht : tail < place) :
    leadingDigit place (d.val*place + tail) = d := by
  obtain ⟨i,hi⟩ := d
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;>
    apply Fin.ext <;> simp only [leadingDigit] <;>
    simp (disch := omega) only [if_pos, if_neg] <;> rfl

/-- Compute each scale once. The decoder uses comparisons and subtraction. -/
def layout : Nat → Nat × (Nat → List Digit)
  | 0 => (1, fun _ => [])
  | k+1 =>
    let (place, lower) := layout k
    (5*place, fun amount =>
      let d := leadingDigit place amount
      d :: lower (amount - d.val*place))

def scale (k : Nat) : Nat := (layout k).1

def decode (k amount : Nat) : List Digit := (layout k).2 amount

def encode : List Digit → Nat
  | [] => 0
  | d :: rest => d.val * scale rest.length + encode rest

@[simp] theorem scale_zero : scale 0 = 1 := rfl

@[simp] theorem scale_succ (k : Nat) : scale (k+1) = 5 * scale k := rfl

theorem scale_eq_pow (k : Nat) : scale k = 5^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scale_succ, ih, Nat.pow_succ, Nat.mul_comm]

theorem encode_lt_scale (ds : List Digit) : encode ds < scale ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := Nat.mul_le_mul_right (scale ds.length) (show d.val ≤ 4 by omega)
    simp only [List.length_cons, scale_succ, encode]
    omega

theorem decode_encode (ds : List Digit) : decode ds.length (encode ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change leadingDigit (scale ds.length) (d.val * scale ds.length + encode ds) ::
      decode ds.length (d.val * scale ds.length + encode ds -
        (leadingDigit (scale ds.length) (d.val * scale ds.length + encode ds)).val *
          scale ds.length) = d :: ds
    rw [leadingDigit_exact d (encode_lt_scale ds), Nat.add_sub_cancel_left, ih]

/-- The integer read from the auxiliary query for a particular labeling. -/
def augmented (cost : Nat) (ds : List Digit) : Nat :=
  cost * scale ds.length + encode ds

theorem augmented_lt_of_cost_lt {a b : Nat} (hab : a < b) (xs ys : List Digit)
    (width : xs.length = ys.length) : augmented a xs < augmented b ys := by
  have bound := encode_lt_scale xs
  have step := Nat.mul_le_mul_right (scale xs.length) (show a + 1 ≤ b from hab)
  unfold augmented
  rw [← width, Nat.add_mul, Nat.one_mul] at *
  omega

/-- Minimizing the augmented objective first minimizes the actual cost. -/
theorem minimum_cost {α : Type} (cost : α → Nat) (digits : α → List Digit)
    (best : α) (width : ∀ a, (digits a).length = (digits best).length)
    (minimum : ∀ a, augmented (cost best) (digits best) ≤ augmented (cost a) (digits a)) :
    ∀ a, cost best ≤ cost a := by
  intro a
  apply Nat.le_of_not_gt
  intro h
  exact (Nat.not_lt.mpr (minimum a)) (augmented_lt_of_cost_lt h _ _ (width a))

theorem decode_augmented (cost : Nat) (ds : List Digit) :
    decode ds.length (augmented cost ds - cost * scale ds.length) = ds := by
  rw [augmented, Nat.add_sub_cancel_left, decode_encode]

/-- Binary threshold search for the leading objective. Only the public number
of search bits depends on the upper bound. All tests are comparisons. -/
def readPrefix (unit : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, amount =>
    let step := 2^k
    if amount < step*unit then readPrefix unit k amount
    else step + readPrefix unit k (amount - step*unit)

theorem prefix_exact {unit tail : Nat} (small : tail < unit) (k value : Nat)
    (bound : value < 2^k) : readPrefix unit k (value * unit + tail) = value := by
  induction k generalizing value with
  | zero =>
    have : value = 0 := by simpa using bound
    subst value
    rfl
  | succ k ih =>
    simp only [Nat.pow_succ, Nat.mul_two] at bound
    by_cases low : value < 2^k
    · have step := Nat.mul_le_mul_right unit (show value+1 ≤ 2^k from low)
      rw [Nat.add_mul, Nat.one_mul] at step
      have test : value*unit + tail < 2^k*unit := by omega
      simp only [readPrefix, if_pos test]
      exact ih _ low
    · have ge : 2^k ≤ value := by omega
      have step := Nat.mul_le_mul_right unit ge
      have test : ¬value*unit + tail < 2^k*unit := by omega
      have rem : value*unit + tail - 2^k*unit = (value-2^k)*unit + tail := by
        rw [Nat.sub_mul]
        omega
      simp only [readPrefix, if_neg test, rem]
      rw [ih _ (by omega)]
      omega

/-- Extract the ordinary objective and the root-distance digits from one
value. The caller supplies enough bits to represent the ordinary objective. -/
def readValue (bits count amount : Nat) : Nat × List Digit :=
  let value := readPrefix (scale count) bits amount
  (value, decode count (amount - value * scale count))

theorem readValue_augmented (ds : List Digit) {bits cost : Nat} (bound : cost < 2^bits) :
    readValue bits ds.length (augmented cost ds) = (cost, ds) := by
  have head := prefix_exact (encode_lt_scale ds) bits cost bound
  change readPrefix (scale ds.length) bits (augmented cost ds) = cost at head
  unfold readValue
  simp only [head, decode_augmented]

/-- Every minimizing labeling for the auxiliary query has exactly the
returned signature and attains the unperturbed minimum. -/
theorem readValue_minimum {α : Type} (cost : α → Nat) (digits : α → List Digit)
    (best : α) {bits : Nat} (bound : cost best < 2^bits)
    (width : ∀ a, (digits a).length = (digits best).length)
    (minimum : ∀ a, augmented (cost best) (digits best) ≤ augmented (cost a) (digits a)) :
    let result := readValue bits (digits best).length (augmented (cost best) (digits best))
    result.2 = digits best ∧ result.1 = cost best ∧ ∀ a, result.1 ≤ cost a := by
  dsimp only
  rw [readValue_augmented _ bound]
  exact ⟨rfl, rfl, minimum_cost cost digits best width minimum⟩

end Multiflow.DoubleClique.LabelQuery
