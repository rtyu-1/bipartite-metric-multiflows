import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! An integer transshipment reduction for the three-terminal packing input.
Fix an arbitrary orientation of each undirected supply edge. Split the
triangle into the single commodity s→t and the fan r→{s,t}. Integral signed
transshipments for the sum and difference of these demands can be converted
into two compatible integral flows if their edge parities agree. -/

namespace Multiflow.ThreeTerminal

/-- Indicator that one of the three terminals lies on the shore. -/
private def ind (x : Bool) : ℤ := if x then 1 else 0

/-- Quota crossing a shore in the triangle; p, q, u are the respective
demands for st, rs, rt. It is zero when the terminals are on one side, and
otherwise the degree of the isolated terminal. -/
def separatedQuota (s t r : Bool) (p q u : ℕ) : ℤ :=
  (if s = t then 0 else (p : ℤ)) +
  (if r = s then 0 else (q : ℤ)) +
  (if r = t then 0 else (u : ℤ))

/-- Every isolating-cut test for the triangle implies both scalar signed
transshipment cut tests. The bits encode the three terminals' shore membership. -/
theorem signedCutBounds (s t r : Bool) (p q u : ℕ) :
    let single := (ind s - ind t) * p
    let fan := (ind r - ind s) * q + (ind r - ind t) * u
    |single + fan| ≤ separatedQuota s t r p q u ∧
    |single - fan| ≤ separatedQuota s t r p q u := by
  cases s <;> cases t <;> cases r <;>
    simp [ind, separatedQuota, abs_le] <;> omega

/-- The source or sink balances of the two signed problems have the same
parity as the total terminal degree, also when some demands vanish. -/
theorem signedCutParity (s t r : Bool) (p q u : ℕ) :
    let single := (ind s - ind t) * p
    let fan := (ind r - ind s) * q + (ind r - ind t) * u
    (single + fan) % 2 = separatedQuota s t r p q u % 2 ∧
    (single - fan) % 2 = separatedQuota s t r p q u % 2 := by
  cases s <;> cases t <;> cases r <;>
    simp [ind, separatedQuota] <;> omega

/-- If x and y carry the same parity as the capacity, their inverse
sum/difference coordinates are integral and share that edge's capacity. -/
theorem halveSignedEdge (c : ℕ) (x y : ℤ)
    (xp : x % 2 = (c : ℤ) % 2) (yp : y % 2 = (c : ℤ) % 2)
    (xb : |x| ≤ (c : ℤ)) (yb : |y| ≤ (c : ℤ)) :
    let f := (x+y)/2
    let g := (x-y)/2
    2*f = x+y ∧ 2*g = x-y ∧ |f| + |g| ≤ (c : ℤ) := by
  obtain ⟨_,_⟩ := abs_le.mp xb
  obtain ⟨_,_⟩ := abs_le.mp yb
  dsimp
  constructor
  · omega
  constructor
  · omega
  · by_cases h₁ : 0 ≤ (x+y)/2 <;> by_cases h₂ : 0 ≤ (x-y)/2 <;>
      simp_all [abs_of_nonneg, abs_of_neg, lt_of_not_ge] <;> omega

/-- Outgoing minus incoming flow, with signed flow measured in an arbitrary
reference orientation. Loops contribute zero and parallel edges have
distinct indices. -/
def divergence {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (flow : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then flow e else 0) - (if head e = v then flow e else 0))

private theorem twice_divergence {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f x y : E → ℤ) (v : V)
    (eqn : ∀ e, 2 * f e = x e + y e) :
    2 * divergence tail head f v = divergence tail head x v + divergence tail head y v := by
  unfold divergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := eqn e
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp [ht, hh] <;> omega

private theorem divergence_neg {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (y : E → ℤ) (v : V) :
    divergence tail head (fun e => -y e) v = - divergence tail head y v := by
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp [ht, hh]

/-- The two signed transshipments yield integer edge flows for the single
commodity and for the one-source fan simultaneously. Vertex balances and
shared undirected edge capacity hold in the same witness. -/
theorem integralSingleAndFan {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (capacity : E → ℕ) (single fan : V → ℤ)
    (plus minus : E → ℤ)
    (hp : ∀ e, |plus e| ≤ (capacity e : ℤ) ∧ plus e % 2 = (capacity e : ℤ) % 2)
    (hm : ∀ e, |minus e| ≤ (capacity e : ℤ) ∧ minus e % 2 = (capacity e : ℤ) % 2)
    (dp : ∀ v, divergence tail head plus v = single v + fan v)
    (dm : ∀ v, divergence tail head minus v = single v - fan v) :
    ∃ f g : E → ℤ, (∀ e, |f e| + |g e| ≤ (capacity e : ℤ)) ∧
      (∀ v, divergence tail head f v = single v) ∧
      (∀ v, divergence tail head g v = fan v) := by
  let f := fun e => (plus e + minus e)/2
  let g := fun e => (plus e - minus e)/2
  have coords (e : E) : 2*f e = plus e + minus e ∧
      2*g e = plus e - minus e ∧ |f e| + |g e| ≤ (capacity e : ℤ) :=
    halveSignedEdge _ _ _ (hp e).2 (hm e).2 (hp e).1 (hm e).1
  refine ⟨f, g, fun e => (coords e).2.2, ?_, ?_⟩
  · intro v
    have h := twice_divergence tail head f plus minus v (fun e => (coords e).1)
    rw [dp, dm] at h
    omega
  · intro v
    have h := twice_divergence tail head g plus (fun e => -minus e) v
      (fun e => by simpa only [sub_eq_add_neg] using (coords e).2.1)
    rw [divergence_neg, dp, dm] at h
    omega

end Multiflow.ThreeTerminal
