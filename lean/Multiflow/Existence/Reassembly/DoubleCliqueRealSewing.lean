import Multiflow.Existence.Reassembly.DoubleCliqueSewingCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Real-weighted branching at a root-facing gate. A path may split between
several physical continuations. Strictly decreasing root distance gives a
finite probability distribution of tight walks; conservation gives every
fragment its original real mass. -/
namespace Multiflow.DoubleClique.RealSewing

open Sewing

variable {n m : ℕ} {G : Network n m} {I : Type} {A : I → Type}
variable [∀ i, Fintype (A i)]

structure System (G : Network n m) (I : Type) (A : I → Type) [∀ i, Fintype (A i)] where
  length : Fin G.nE → ℕ
  gate : I → Fin G.nV
  root : I → Terminal n m
  distance : I → ℕ
  step (i : I) : A i → BankStep G length gate root distance i
  prob (i : I) : A i → ℝ
  nonneg (i a) : 0 ≤ prob i a
  total (i) : ∑ a, prob i a = 1

variable (S : System G I A)

def next (i : I) (a : A i) : Option I :=
  match S.step i a with
  | .terminal .. => none
  | .sleeve j .. => some j

def fragmentPrice (l : Fin G.nE → ℕ) (f : Sigma A) : ℕ :=
  match S.step f.1 f.2 with
  | .terminal p _ => p.price l
  | .sleeve _ p _ _ _ => p.price l

/-- The trace records precisely which physical fragment choices built this
walk, including repeated traversals of physical edges. -/
structure Itinerary (i : I) where
  walk : Walk G (S.gate i) (G.terminal (S.root i))
  tight : walk.price S.length = S.distance i
  trace : List (Sigma A)

abbrev Dist (X : Type) := List (ℝ × X)

noncomputable def eval {X : Type} (D : Dist X) (f : X → ℝ) : ℝ :=
  (D.map fun z => z.1 * f z.2).sum

private theorem eval_append {X : Type} (L R : Dist X) (f : X → ℝ) :
    eval (L ++ R) f = eval L f + eval R f := by simp [eval]

theorem eval_choices {B X : Type} [Fintype B] (D : B → Dist X) (f : X → ℝ) :
    eval (Finset.univ.toList.flatMap D) f = ∑ b, eval (D b) f := by
  classical
  rw [← Finset.sum_map_toList]
  induction (Finset.univ : Finset B).toList with
  | nil => rfl
  | cons h t ih => simp [eval_append, ih]

theorem eval_map {X Y : Type} (D : Dist X) (t : ℝ) (h : X → Y) (f : Y → ℝ) :
    eval (D.map fun z => (t * z.1, h z.2)) f = t * eval D (fun x => f (h x)) := by
  induction D with
  | nil => simp [eval]
  | cons z D ih =>
    simp only [List.map_cons, eval, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem eval_add_constant {X : Type} (D : Dist X) (c : ℝ) (f : X → ℝ) :
    eval D (fun x => c + f x) = c * eval D (fun _ => 1) + eval D f := by
  induction D with
  | nil => simp [eval]
  | cons z D ih =>
    simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private def leaf (i : I) (a : A i) (p : Walk G (S.gate i) (G.terminal (S.root i)))
    (len : p.price S.length = S.distance i) :
    Itinerary S i where
  walk := p
  tight := len
  trace := [⟨i,a⟩]

private def extend (i : I) (a : A i) (j : I) (p : Walk G (S.gate i) (S.gate j))
    (same : S.root j = S.root i)
    (len : p.price S.length + S.distance j = S.distance i)
    (q : Itinerary S j) : Itinerary S i where
  walk := p.append (q.walk.castEnd (congrArg G.terminal same))
  tight := by simpa only [Walk.price_append, Walk.price_castEnd, q.tight] using len
  trace := ⟨i,a⟩ :: q.trace

private noncomputable def branch (i : I) (a : A i)
    (after : ∀ j, Dist (Itinerary S j)) : Dist (Itinerary S i) :=
  match S.step i a with
  | .terminal p len => [(S.prob i a, leaf S i a p len)]
  | .sleeve j p same _ len =>
    (after j).map fun z => (S.prob i a * z.1, extend S i a j p same len z.2)

private noncomputable def paths : (fuel : ℕ) → ∀ i, Dist (Itinerary S i)
  | 0, _ => []
  | k+1, i => Finset.univ.toList.flatMap fun a => branch S i a (paths k)

/-- Distribution of real weighted physical walks all the way to the terminal. -/
noncomputable def toRoot (i : I) : Dist (Itinerary S i) := paths S (S.distance i + 1) i

private theorem paths_stable (k : ℕ) (i : I) (h : S.distance i < k) :
    paths S k i = toRoot S i := by
  unfold toRoot
  suffices ∀ t, S.distance i < t → paths S k i = paths S t i from this _ (by omega)
  intro t ht
  cases k with
  | zero => omega
  | succ k =>
    cases t with
    | zero => omega
    | succ t =>
      unfold paths
      congr 1
      funext a
      unfold branch
      cases hs : S.step i a with
      | terminal p len => rfl
      | sleeve j p same pos len =>
        have hj : S.distance j < k := by omega
        have h' : S.distance j < t := by omega
        simp only
        rw [paths_stable k j hj, paths_stable t j h']
termination_by S.distance i

private theorem root_equation (i : I) :
    toRoot S i = Finset.univ.toList.flatMap fun a => branch S i a (toRoot S) := by
  change (Finset.univ.toList.flatMap fun a => branch S i a (paths S (S.distance i))) = _
  congr 1
  funext a
  unfold branch
  cases hs : S.step i a with
  | terminal p len => rfl
  | sleeve j p same pos len =>
    have h : S.distance j < S.distance i := by omega
    simp only
    rw [paths_stable S _ j h]

theorem toRoot_mass (i : I) : eval (toRoot S i) (fun _ => 1) = 1 := by
  rw [root_equation, eval_choices]
  trans ∑ a, S.prob i a
  swap
  · exact S.total i
  apply Fintype.sum_congr
  intro a
  unfold branch
  cases hs : S.step i a with
  | terminal p len => simp [eval]
  | sleeve j p same pos len =>
    have h : S.distance j < S.distance i := by omega
    rw [eval_map, toRoot_mass j, mul_one]
termination_by S.distance i

theorem toRoot_nonneg (i : I) : ∀ z ∈ toRoot S i, 0 ≤ z.1 := by
  rw [root_equation]
  intro z hz
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  unfold branch at ha
  cases hs : S.step i a with
  | terminal p len =>
    simp [hs] at ha
    subst z
    exact S.nonneg i a
  | sleeve j p same pos len =>
    simp only [hs] at ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have h : S.distance j < S.distance i := by omega
    exact mul_nonneg (S.nonneg i a) (toRoot_nonneg j y hy)
termination_by S.distance i

noncomputable def expected (bill : Sigma A → ℝ) (i : I) : ℝ :=
  eval (toRoot S i) fun q => (q.trace.map bill).sum

theorem expected_step (bill : Sigma A → ℝ) (i : I) :
    expected S bill i = ∑ a, S.prob i a * (bill ⟨i,a⟩ +
      (next S i a).elim 0 (expected S bill)) := by
  unfold expected
  rw [root_equation, eval_choices]
  apply Fintype.sum_congr
  intro a
  unfold branch next
  cases hs : S.step i a with
  | terminal p len => simp [eval, leaf]
  | sleeve j p same pos len =>
    rw [eval_map]
    simp only [extend, List.map_cons, List.sum_cons, Option.elim_some]
    rw [eval_add_constant, toRoot_mass, mul_one]

theorem toRoot_account (l : Fin G.nE → ℕ) (i : I) (z : ℝ × Itinerary S i)
    (hz : z ∈ toRoot S i) :
    z.2.walk.price l = (z.2.trace.map (fragmentPrice S l)).sum := by
  rw [root_equation] at hz
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  unfold branch at ha
  cases hs : S.step i a with
  | terminal p len =>
    simp [hs] at ha
    subst z
    simp [leaf, fragmentPrice, hs]
  | sleeve j p same pos len =>
    simp only [hs] at ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have h : S.distance j < S.distance i := by omega
    simp [extend, fragmentPrice, hs, toRoot_account l j y hy]
termination_by S.distance i

section Marginals

variable [Fintype I]

/-- Total mass reaching a state from a previous physical fragment. -/
noncomputable def incoming [DecidableEq I] (mass : I → ℝ) (k : I) : ℝ :=
  ∑ i, ∑ a, if next S i a = some k then mass i * S.prob i a else 0

private theorem transfer [DecidableEq I] (mass V : I → ℝ) :
    (∑ k, incoming S mass k * V k) =
    ∑ i, ∑ a, (mass i * S.prob i a) * (next S i a).elim 0 V := by
  classical
  unfold incoming
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro i
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro a
  cases h : next S i a with
  | none => simp
  | some j => simp [ite_mul, eq_comm]

/-- Starting real walks with the prescribed source masses uses each
physical fragment (i,a) with mass mass i * prob i a. A test bill may pick
one fragment, one sleeve, or the physical edge price of every fragment. -/
theorem real_marginals [DecidableEq I] (source mass : I → ℝ)
    (balanced : ∀ i, source i + incoming S mass i = mass i) (bill : Sigma A → ℝ) :
    (∑ i, source i * expected S bill i) =
      ∑ i, ∑ a, (mass i * S.prob i a) * bill ⟨i,a⟩ := by
  let V := expected S bill
  have splitMass : (∑ i, source i * V i) + (∑ i, incoming S mass i * V i) =
      ∑ i, mass i * V i := by
    rw [← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    rw [← add_mul, balanced]
  have splitBill : (∑ i, mass i * V i) =
      (∑ i, ∑ a, (mass i * S.prob i a) * bill ⟨i,a⟩) +
      (∑ i, ∑ a, (mass i * S.prob i a) * (next S i a).elim 0 V) := by
    rw [← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    change mass i * expected S bill i = _
    rw [expected_step, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro a
    dsimp only [V]
    ring
  rw [transfer, splitBill] at splitMass
  exact add_right_cancel splitMass

end Marginals

/-- Two independently sampled root banks are joined through the given middle
walk. A neutral two-legged join uses the first leg followed by the reverse
of the second. -/
structure Joined (i j : I) (L : ℕ) where
  walk : Walk G (G.terminal (S.root i)) (G.terminal (S.root j))
  tight : walk.price S.length = L
  trace : List (Sigma A)

private def joinWalk (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L)
    (p : Itinerary S i) (q : Itinerary S j) : Joined S i j L where
  walk := (p.walk.reverse.append mid).append q.walk
  tight := by simpa only [Walk.price_append, Walk.price_reverse, p.tight, q.tight] using hl
  trace := p.trace ++ q.trace

noncomputable def sew (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L) : Dist (Joined S i j L) :=
  (toRoot S i).flatMap fun p =>
    (toRoot S j).map fun q => (p.1*q.1, joinWalk S i j mid L hl p.2 q.2)

private theorem eval_flatMap {X Y : Type} (D : Dist X) (F : ℝ × X → Dist Y) (g : Y → ℝ) :
    eval (D.flatMap F) g = (D.map fun p => eval (F p) g).sum := by
  induction D with
  | nil => rfl
  | cons p tail ih => simp [eval_append, ih]

theorem sew_mass (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L) :
    eval (sew S i j mid L hl) (fun _ => 1) = 1 := by
  unfold sew
  rw [eval_flatMap]
  simp only [eval_map, toRoot_mass, mul_one]
  simpa [eval] using toRoot_mass S i

theorem sew_nonneg (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L) :
    ∀ z ∈ sew S i j mid L hl, 0 ≤ z.1 := by
  intro z hz
  obtain ⟨p,hp,hmap⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmap
  exact mul_nonneg (toRoot_nonneg S i p hp) (toRoot_nonneg S j q hq)

theorem sew_account (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L) (l : Fin G.nE → ℕ)
    (z : ℝ × Joined S i j L) (hz : z ∈ sew S i j mid L hl) :
    z.2.walk.price l = mid.price l + (z.2.trace.map (fragmentPrice S l)).sum := by
  obtain ⟨p,hp,hmap⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmap
  simp [joinWalk, toRoot_account S l i p hp, toRoot_account S l j q hq, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc]

theorem sew_expected (i j : I) (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ)
    (hl : S.distance i + mid.price S.length + S.distance j = L) (bill : Sigma A → ℝ) :
    eval (sew S i j mid L hl) (fun z => (z.trace.map bill).sum) =
      expected S bill i + expected S bill j := by
  unfold sew
  rw [eval_flatMap]
  let f (p : Itinerary S i) := (p.trace.map bill).sum
  have each (p : ℝ × Itinerary S i) :
      eval ((toRoot S j).map fun q => (p.1*q.1, joinWalk S i j mid L hl p.2 q.2))
        (fun z => (z.trace.map bill).sum) = p.1 * (f p.2 + expected S bill j) := by
    rw [eval_map (toRoot S j) p.1 (joinWalk S i j mid L hl p.2)]
    simp only [joinWalk, List.map_append, List.sum_append]
    rw [eval_add_constant, toRoot_mass, mul_one]
    rfl
  simp_rw [each]
  change eval (toRoot S i) (fun p => f p + expected S bill j) = _
  simp_rw [add_comm (f _) (expected S bill j)]
  rw [eval_add_constant, toRoot_mass, mul_one, add_comm]
  rfl

/-- The probability law at an active gate is computed from original real
fragment masses. Restricting to active gates makes each denominator positive. -/
noncomputable def fromWeights (length : Fin G.nE → ℕ) (gate : I → Fin G.nV)
    (root : I → Terminal n m) (distance : I → ℕ)
    (step : ∀ i, A i → BankStep G length gate root distance i)
    (w : ∀ i, A i → ℝ) (nn : ∀ i a, 0 ≤ w i a)
    (pos : ∀ i, 0 < ∑ a, w i a) : System G I A where
  length := length
  gate := gate
  root := root
  distance := distance
  step := step
  prob i a := w i a * (∑ b, w i b)⁻¹
  nonneg i a := mul_nonneg (nn i a) (inv_nonneg.mpr (pos i).le)
  total i := by rw [← Finset.sum_mul, mul_inv_cancel₀ (pos i).ne']

theorem fromWeights_marginal (length : Fin G.nE → ℕ) (gate : I → Fin G.nV)
    (root : I → Terminal n m) (distance : I → ℕ)
    (step : ∀ i, A i → BankStep G length gate root distance i)
    (w : ∀ i, A i → ℝ) (nn : ∀ i a, 0 ≤ w i a)
    (pos : ∀ i, 0 < ∑ a, w i a) (i : I) (a : A i) :
    (∑ b, w i b) * (fromWeights length gate root distance step w nn pos).prob i a = w i a := by
  change (∑ b, w i b) * (w i a * (∑ b, w i b)⁻¹) = w i a
  rw [mul_left_comm, mul_inv_cancel₀ (pos i).ne', mul_one]

section Family

variable {J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- One entrance on each side of each central join. -/
noncomputable def entrances (left right : J → I) (weight : J → ℝ) (i : I) : ℝ :=
  ∑ j, ((if left j = i then weight j else 0) + (if right j = i then weight j else 0))

private theorem weight_entrances (left right : J → I) (weight : J → ℝ) (V : I → ℝ) :
    ∑ i, entrances left right weight i * V i = ∑ j, weight j * (V (left j) + V (right j)) := by
  classical
  unfold entrances
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro j
  simp [add_mul, ite_mul, Finset.sum_add_distrib, mul_add]

/-- The finite real family of terminal-to-terminal walks realizes the entire
local fragment mass vector under the balance equations. The seam mass is
preserved separately by sew_mass. The test bill can select a single indexed
local fragment even when another fragment follows the same physical edges. -/
theorem sewn_family_marginals (left right : J → I) (weight : J → ℝ) (mass : I → ℝ)
    (mid : ∀ j, Walk G (S.gate (left j)) (S.gate (right j))) (L : J → ℕ)
    (tight : ∀ j, S.distance (left j) + (mid j).price S.length + S.distance (right j) = L j)
    (balance : ∀ i, entrances left right weight i + incoming S mass i = mass i)
    (bill : Sigma A → ℝ) :
    (∑ j, weight j * eval (sew S (left j) (right j) (mid j) (L j) (tight j))
      (fun z => (z.trace.map bill).sum)) = ∑ i, ∑ a, (mass i * S.prob i a) * bill ⟨i,a⟩ := by
  simp_rw [sew_expected]
  rw [← weight_entrances]
  exact real_marginals S _ _ balance bill

theorem eval_congr_mem {X : Type} (D : Dist X) (f g : X → ℝ)
    (h : ∀ z ∈ D, f z.2 = g z.2) : eval D f = eval D g := by
  unfold eval
  congr 1
  exact List.map_congr_left fun z hz => congrArg (z.1 * ·) (h z hz)

/-- At arbitrary physical edge prices the total sewn walk load equals the
sum of the weighted middle and local fragment loads, counting every repeated
traversal. Indicator prices specialize this identity to an individual edge. -/
theorem sewn_family_price (left right : J → I) (weight : J → ℝ) (mass : I → ℝ)
    (mid : ∀ j, Walk G (S.gate (left j)) (S.gate (right j))) (L : J → ℕ)
    (tight : ∀ j, S.distance (left j) + (mid j).price S.length + S.distance (right j) = L j)
    (balance : ∀ i, entrances left right weight i + incoming S mass i = mass i)
    (l : Fin G.nE → ℕ) :
    (∑ j, weight j * eval (sew S (left j) (right j) (mid j) (L j) (tight j))
      (fun z => (z.walk.price l : ℝ))) =
      (∑ j, weight j * ((mid j).price l : ℝ)) +
      ∑ i, ∑ a, (mass i * S.prob i a) * (fragmentPrice S l ⟨i,a⟩ : ℝ) := by
  let bill : Sigma A → ℝ := fun k => (fragmentPrice S l k : ℝ)
  have castSum (T : List (Sigma A)) : ((T.map (fragmentPrice S l)).sum : ℝ) =
      (T.map bill).sum := by
    induction T with
    | nil => simp
    | cons f T ih => simp [bill, ih]
  have each (j : J) : eval (sew S (left j) (right j) (mid j) (L j) (tight j))
        (fun z => (z.walk.price l : ℝ)) = ((mid j).price l : ℝ) +
      eval (sew S (left j) (right j) (mid j) (L j) (tight j))
        (fun z => (z.trace.map bill).sum) := by
    rw [eval_congr_mem _ _ (fun z => ((mid j).price l : ℝ) + (z.trace.map bill).sum)]
    · rw [eval_add_constant, sew_mass, mul_one]
    · intro z hz
      rw [sew_account S _ _ _ _ _ l z hz, Nat.cast_add, castSum]
  simp_rw [each, mul_add]
  rw [Finset.sum_add_distrib, sewn_family_marginals S left right weight mass mid L tight balance bill]

end Family

end Multiflow.DoubleClique.RealSewing
