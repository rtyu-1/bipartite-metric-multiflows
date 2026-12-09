import Multiflow.Model.Networks.ThreeTerminal
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Parity-constrained transshipment on finite undirected multigraphs. Expand
integer capacities into unit copies, orient the copies by matching them to
tail slots using Hall's marriage theorem, and sum the unit signs on each
original edge. Applying this twice yields a three-terminal packing in edge
flow form. -/

namespace Multiflow.ThreeTerminal
open Finset

/-- Hall's theorem chooses a tail at one actual end of each unit edge, using
every prescribed tail slot exactly once. Testing all ordinary vertex shores
suffices, including for multigraphs with loops. -/
theorem orientToSlots {V E S : Type*} [Fintype E] [Fintype S] [DecidableEq V] [DecidableEq S]
    (tail head : E → V) (loc : S → V)
    (total : Fintype.card E = Fintype.card S)
    (shore : ∀ X : Finset V,
      (univ.filter fun e => tail e ∈ X ∧ head e ∈ X).card ≤
      (univ.filter fun s => loc s ∈ X).card) :
    ∃ g : E ≃ S, ∀ e, loc (g e) = tail e ∨ loc (g e) = head e := by
  classical
  let opts (e : E) := univ.filter fun s => loc s = tail e ∨ loc s = head e
  have hall (A : Finset E) : A.card ≤ (A.biUnion opts).card := by
    let X := A.image tail ∪ A.image head
    have hi : A ⊆ univ.filter (fun e => tail e ∈ X ∧ head e ∈ X) := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ he),
        mem_union_right _ (mem_image_of_mem _ he)⟩
    have hs : univ.filter (fun s => loc s ∈ X) ⊆ A.biUnion opts := by
      intro z hz
      rcases mem_union.mp (mem_filter.mp hz).2 with h | h
      · obtain ⟨e, he, eq⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inl eq.symm⟩⟩
      · obtain ⟨e, he, eq⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inr eq.symm⟩⟩
    exact (card_le_card hi).trans ((shore X).trans (card_le_card hs))
  obtain ⟨f, hfi, hfe⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,total⟩), ?_⟩
  exact fun e => (mem_filter.mp (hfe e)).2

/-- A loop contributes two incidences and zero cut edges. -/
def unitDegree {V E : Type*} [Fintype E] [DecidableEq V] (tail head : E → V) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then 1 else 0) + (if head e = v then 1 else 0))

def unitBoundary {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) : ℤ :=
  ∑ e, (if (tail e ∈ X) ↔ (head e ∈ X) then 0 else 1)

private theorem sumDeg {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) :
    ∑ v ∈ X, unitDegree tail head v =
      2 * ((univ.filter fun e => tail e ∈ X ∧ head e ∈ X).card : ℤ) +
      unitBoundary tail head X := by
  classical
  unfold unitDegree unitBoundary
  rw [sum_comm, card_filter]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [sum_add_distrib]
  by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X <;> simp [ht, hh]


private theorem slotCount {V : Type*} [Fintype V] [DecidableEq V]
    (m : V → ℕ) (X : Finset V) :
    (univ.filter fun z : Σ v, Fin (m v) => z.1 ∈ X).card = ∑ v ∈ X, m v := by
  classical
  have h : (univ.filter fun z : Σ v, Fin (m v) => z.1 ∈ X) =
      X.sigma (fun v => (univ : Finset (Fin (m v)))) := by
    ext ⟨v,i⟩
    simp
  rw [h, card_sigma]
  simp

/-- A parity-correct integral signed transshipment for every finite
unit-capacity multigraph satisfying its scalar cut bounds. The construction
orients each actual edge, so its signed flow is always +1 or −1. -/
theorem unitSignedTransshipment {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (b : V → ℤ) (total : ∑ v, b v = 0)
    (even : ∀ v, (unitDegree tail head v + b v) % 2 = 0)
    (cuts : ∀ X : Finset V, |∑ v ∈ X, b v| ≤ unitBoundary tail head X) :
    ∃ flow : E → ℤ, (∀ e, flow e = 1 ∨ flow e = -1) ∧
      ∀ v, divergence tail head flow v = b v := by
  classical
  let m (v : V) := ((unitDegree tail head v + b v)/2).toNat
  have mEq (v : V) : 2*(m v : ℤ) = unitDegree tail head v + b v := by
    have hc := (abs_le.mp (cuts {v})).1
    have hd := sumDeg tail head {v}
    simp only [sum_singleton] at hc hd
    have parity := even v
    dsimp [m]
    omega
  have mSum (X : Finset V) : 2 * ((∑ v ∈ X, m v : ℕ) : ℤ) =
      2 * ((univ.filter fun e => tail e ∈ X ∧ head e ∈ X).card : ℤ) +
      unitBoundary tail head X + ∑ v ∈ X, b v := by
    push_cast
    rw [mul_sum, sum_congr rfl (fun v _ => mEq v), sum_add_distrib, sumDeg]
  have nt : Fintype.card E = Fintype.card (Σ v, Fin (m v)) := by
    have h := mSum univ
    have hB : unitBoundary tail head univ = 0 := by simp [unitBoundary]
    simp only [mem_univ, and_self, filter_true_of_mem, card_univ, hB, total, add_zero] at h
    have hallE : (univ.filter fun _ : E => True) = univ := by simp
    rw [hallE, card_univ] at h
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  have hc (X : Finset V) : (univ.filter fun e => tail e ∈ X ∧ head e ∈ X).card ≤
        (univ.filter fun z : Σ v, Fin (m v) => z.1 ∈ X).card := by
    rw [slotCount]
    have h₁ := mSum X
    have h₂ := (abs_le.mp (cuts X)).1
    omega
  obtain ⟨g, hg⟩ := orientToSlots tail head (fun z : Σ v, Fin (m v) => z.1) nt hc
  let flow (e : E) : ℤ := if (g e).1 = tail e then 1 else -1
  refine ⟨flow, fun e => by unfold flow; split <;> simp, ?_⟩
  intro v
  have assigned : (∑ e : E, (if (g e).1 = v then (1:ℤ) else 0)) = (m v : ℤ) := by
    calc
      _ = ∑ z : Σ u, Fin (m u), (if z.1 = v then (1:ℤ) else 0) :=
        Fintype.sum_equiv g _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ x, (if x = v then (m x : ℤ) else 0) := by
            apply sum_congr rfl
            intro x _
            by_cases hx : x = v <;> simp [hx]
          _ = _ := by simp
  have h : divergence tail head flow v + unitDegree tail head v =
      ∑ e, 2 * (if (g e).1 = v then (1:ℤ) else 0) := by
    unfold divergence unitDegree
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rcases hg e with h | h <;> by_cases H : tail e = v <;> by_cases K : head e = v <;>
      simp_all [flow, eq_comm]
  rw [← mul_sum, assigned, mEq] at h
  omega

def weightedDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c : E → ℕ) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then (c e : ℤ) else 0) + (if head e = v then (c e : ℤ) else 0))

def weightedBoundary {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c : E → ℕ) (X : Finset V) : ℤ :=
  ∑ e, (if (tail e ∈ X) ↔ (head e ∈ X) then 0 else (c e : ℤ))

private theorem sumSigns {I : Type*} (s : Finset I) (sign : I → ℤ)
    (hs : ∀ i ∈ s, sign i = 1 ∨ sign i = -1) :
    |∑ i ∈ s, sign i| ≤ (s.card : ℤ) ∧ (∑ i ∈ s, sign i) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ⟨bound, parity⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨_,_⟩ := abs_le.mp bound
    rcases hs i (mem_insert_self _ _) with h | h <;>
      simp only [sum_insert hi, card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one, h, abs_le] <;>
      omega

/-- Parity-constrained integral scalar transshipment for arbitrary original
integer capacities. Unit copies are aggregated back into a single signed
flow value for each original edge. -/
theorem signedTransshipment {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c : E → ℕ) (b : V → ℤ) (total : ∑ v, b v = 0)
    (even : ∀ v, (weightedDegree tail head c v + b v) % 2 = 0)
    (cuts : ∀ X : Finset V, |∑ v ∈ X, b v| ≤ weightedBoundary tail head c X) :
    ∃ flow : E → ℤ, (∀ e, |flow e| ≤ (c e : ℤ) ∧ flow e % 2 = (c e : ℤ) % 2) ∧
      ∀ v, divergence tail head flow v = b v := by
  let l (z : Σ e, Fin (c e)) := tail z.1
  let r (z : Σ e, Fin (c e)) := head z.1
  have de (v : V) : unitDegree l r v = weightedDegree tail head c v := by
    unfold unitDegree weightedDegree
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro e _
    dsimp [l,r]
    by_cases a : tail e = v <;> by_cases b : head e = v <;> simp [a,b]; omega
  have ce (X : Finset V) : unitBoundary l r X = weightedBoundary tail head c X := by
    unfold unitBoundary weightedBoundary
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro e _
    dsimp [l,r]
    by_cases a : tail e ∈ X <;> by_cases b : head e ∈ X <;> simp [a,b]
  obtain ⟨sign, hs, hd⟩ := unitSignedTransshipment l r b total
    (fun v => (de v) ▸ even v) (fun X => (ce X) ▸ cuts X)
  let f e := ∑ i : Fin (c e), sign ⟨e,i⟩
  refine ⟨f, ?_, ?_⟩
  · intro e
    simpa [f] using sumSigns univ (fun i : Fin (c e) => sign ⟨e,i⟩) (fun i _ => hs ⟨e,i⟩)
  · intro v
    rw [← hd v]
    unfold divergence
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro e _
    dsimp [l,r,f]
    by_cases a : tail e = v <;> by_cases b : head e = v <;> simp [a,b]

/-- Divergence vector of a single routed terminal pair. -/
def pairBalance {V : Type*} [DecidableEq V] (s t : V) (p : ℕ) (v : V) : ℤ :=
  (if s = v then (p : ℤ) else 0) - (if t = v then (p : ℤ) else 0)

private theorem balSum {V : Type*} [DecidableEq V] (s t : V) (p : ℕ) (X : Finset V) :
    ∑ v ∈ X, pairBalance s t p v =
    ((if s ∈ X then (1:ℤ) else 0) - (if t ∈ X then 1 else 0)) * p := by
  unfold pairBalance
  rw [sum_sub_distrib]
  by_cases hs : s ∈ X <;> by_cases ht : t ∈ X <;> simp [hs,ht]

/-- Given the isolating cuts and joint parity of a three-terminal instance,
construct integral signed flows for s→t and r→{s,t} with *joint* edge
capacities. Here `p,q,u` are the respective st, rs, rt quotas. -/
theorem triangleEdgePacking {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (cap : E → ℕ) (s t r : V) (p q u : ℕ)
    (cuts : ∀ X : Finset V, separatedQuota (decide (s ∈ X)) (decide (t ∈ X))
        (decide (r ∈ X)) p q u ≤ weightedBoundary tail head cap X)
    (even : ∀ v, (weightedDegree tail head cap v +
      separatedQuota (decide (s = v)) (decide (t = v)) (decide (r = v)) p q u) % 2 = 0) :
    ∃ f g : E → ℤ, (∀ e, |f e| + |g e| ≤ (cap e : ℤ)) ∧
      (∀ v, divergence tail head f v = pairBalance s t p v) ∧
      (∀ v, divergence tail head g v = pairBalance r s q v + pairBalance r t u v) := by
  let a := pairBalance s t p
  let b v := pairBalance r s q v + pairBalance r t u v
  have sums (X : Finset V) :
      |∑ v ∈ X, (a v + b v)| ≤ weightedBoundary tail head cap X ∧
      |∑ v ∈ X, (a v - b v)| ≤ weightedBoundary tail head cap X := by
    have h := signedCutBounds (decide (s ∈ X)) (decide (t ∈ X)) (decide (r ∈ X)) p q u
    dsimp only at h
    dsimp [a,b]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib]
    simp only [balSum]
    change _ at h
    have hc := cuts X
    by_cases hs : s ∈ X <;> by_cases ht : t ∈ X <;> by_cases hr : r ∈ X <;>
      simp_all [separatedQuota, abs_le] <;> omega
  have degrees (v : V) :
      (weightedDegree tail head cap v + (a v + b v)) % 2 = 0 ∧
      (weightedDegree tail head cap v + (a v - b v)) % 2 = 0 := by
    have h := even v
    by_cases hs : s = v <;> by_cases ht : t = v <;> by_cases hr : r = v <;>
      simp_all [a,b,pairBalance,separatedQuota] <;> omega
  have ta : ∑ v, a v = 0 := by simpa [a] using balSum s t p univ
  have tb : ∑ v, b v = 0 := by dsimp [b]; rw [sum_add_distrib, balSum, balSum]; simp
  obtain ⟨plus,hp,dp⟩ := signedTransshipment tail head cap (fun v => a v + b v)
    (by rw [sum_add_distrib, ta, tb, add_zero]) (fun v => (degrees v).1) (fun X => (sums X).1)
  obtain ⟨minus,hm,dm⟩ := signedTransshipment tail head cap (fun v => a v - b v)
    (by rw [sum_sub_distrib, ta, tb, sub_self]) (fun v => (degrees v).2) (fun X => (sums X).2)
  exact integralSingleAndFan tail head cap a b plus minus hp hm dp dm

end Multiflow.ThreeTerminal
