import Multiflow.Optimization.Pricing.DoubleCliqueOptimizedPricing

/-! Recover rational root distances from the coordinates already present in
the sparse pricing LP. A single maximum of coordinate gaps suffices per
root and site, including at isolated vertices and on disconnected inputs. -/
namespace Multiflow.DoubleClique.CoordinateDistances

variable {ι V : Type*} {n m : ℕ}

/-- Maximum absolute change over the listed coordinates, with empty maximum zero. -/
def distance (axes : List ι) (p : ι → V → ℚ) (u v : V) : ℚ :=
  axes.foldr (fun i d => max |p i u - p i v| d) 0

/-- Arithmetic/comparison count for one evaluation of the coordinate maximum.
A coordinate requires a subtraction, a sign test, and a maximum comparison.
Only negative differences require the fourth operation, negation. -/
def distanceWithWork (axes : List ι) (p : ι → V → ℚ) (u v : V) : ℚ × ℕ :=
  axes.foldr (fun i acc =>
    let z := p i u - p i v
    if z < 0 then (max (-z) acc.1, acc.2 + 4)
    else (max z acc.1, acc.2 + 3)) (0, 0)

theorem distanceWithWork_spec (axes : List ι) (p : ι → V → ℚ) (u v : V) :
    (distanceWithWork axes p u v).1 = distance axes p u v ∧
    (distanceWithWork axes p u v).2 ≤ 4 * axes.length := by
  induction axes with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons i xs ih =>
    by_cases h : p i u - p i v < 0
    · simp only [distanceWithWork, distance, List.foldr_cons, if_pos h, abs_of_neg h,
          List.length_cons]
      change (max _ (distanceWithWork xs p u v).1 = max _ (distance xs p u v)) ∧
        (distanceWithWork xs p u v).2 + 4 ≤ 4 * (xs.length + 1)
      exact ⟨congrArg _ ih.1, by omega⟩
    · simp only [distanceWithWork, distance, List.foldr_cons, if_neg h, abs_of_nonneg (le_of_not_gt h),
          List.length_cons]
      change (max _ (distanceWithWork xs p u v).1 = max _ (distance xs p u v)) ∧
        (distanceWithWork xs p u v).2 + 3 ≤ 4 * (xs.length + 1)
      exact ⟨congrArg _ ih.1, by omega⟩

private theorem distance_nonneg (axes : List ι) (p : ι → V → ℚ) (u v : V) :
    0 ≤ distance axes p u v := by
  induction axes with
  | nil => exact le_rfl
  | cons i xs _ => exact (abs_nonneg _).trans (le_max_left _ _)

private theorem coordinate_le (axes : List ι) (p : ι → V → ℚ) (u v : V)
    {i : ι} (mem : i ∈ axes) : |p i u - p i v| ≤ distance axes p u v := by
  induction axes with
  | nil => simp at mem
  | cons j xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact le_max_left _ _
    · exact (ih tail).trans (le_max_right _ _)

private theorem distance_le (axes : List ι) (p : ι → V → ℚ) (u v : V) {b : ℚ}
    (pos : 0 ≤ b) (bound : ∀ i ∈ axes, |p i u - p i v| ≤ b) :
    distance axes p u v ≤ b := by
  induction axes with
  | nil => exact pos
  | cons i xs ih =>
    exact max_le (bound i List.mem_cons_self)
      (ih fun j hj => bound j (List.mem_cons_of_mem i hj))

private theorem distance_self (axes : List ι) (p : ι → V → ℚ) (u : V) :
    distance axes p u u = 0 :=
  le_antisymm (distance_le _ _ _ _ le_rfl (by simp)) (distance_nonneg ..)

private theorem distance_symm (axes : List ι) (p : ι → V → ℚ) (u v : V) :
    distance axes p u v = distance axes p v u := by
  induction axes with
  | nil => rfl
  | cons i xs ih =>
    change max |p i u - p i v| (distance xs p u v) =
      max |p i v - p i u| (distance xs p v u)
    rw [abs_sub_comm (p i u), ih]

private theorem triangle (axes : List ι) (p : ι → V → ℚ) (u v w : V) :
    distance axes p u w ≤ distance axes p u v + distance axes p v w :=
  distance_le _ _ _ _ (add_nonneg (distance_nonneg ..) (distance_nonneg ..))
    (fun i hi => (abs_sub_le (p i u) (p i v) (p i w)).trans
      (add_le_add (coordinate_le _ _ _ _ hi) (coordinate_le _ _ _ _ hi)))

def fromRoot (G : Network n m) (axes : List ι) (p : ι → Fin G.nV → ℚ)
    (t : Terminal n m) (v : Fin G.nV) : ℚ :=
  distance axes p (G.terminal t) v

/-- The five metric inequalities needed for threshold rounding. -/
def RootDistances (G : Network n m) (l : Fin G.nE → ℚ)
    (d : Terminal n m → Fin G.nV → ℚ) : Prop :=
  (∀ t v, 0 ≤ d t v) ∧
  (∀ t, d t (G.terminal t) = 0) ∧
  (∀ t e, |d t (G.edge e).1 - d t (G.edge e).2| ≤ l e) ∧
  (∀ s t v, (dist s t : ℚ) ≤ d s v + d t v) ∧
  (∀ s t e, (dist s t : ℚ) ≤ d s (G.edge e).1 + l e + d t (G.edge e).2)

theorem fromRoot_spec (G : Network n m) (axes : List ι) (p : ι → Fin G.nV → ℚ)
    (l : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ l e)
    (short : ∀ i ∈ axes, ∀ e, |p i (G.edge e).1 - p i (G.edge e).2| ≤ l e)
    (sep : ∀ s t, ∃ i ∈ axes, (dist s t : ℚ) ≤ |p i (G.terminal s) - p i (G.terminal t)|) :
    RootDistances G l (fromRoot G axes p) := by
  let D := distance axes p
  have edge (e) : D (G.edge e).1 (G.edge e).2 ≤ l e :=
    distance_le _ _ _ _ (nn e) (fun i hi => short i hi e)
  have separation (s t) : (dist s t : ℚ) ≤ D (G.terminal s) (G.terminal t) := by
    obtain ⟨i,mem,bound⟩ := sep s t
    exact bound.trans (coordinate_le _ _ _ _ mem)
  refine ⟨fun _ _ => distance_nonneg .., fun _ => distance_self .., ?_, ?_, ?_⟩
  · intro t e
    have uv := triangle axes p (G.terminal t) (G.edge e).1 (G.edge e).2
    have vu := triangle axes p (G.terminal t) (G.edge e).2 (G.edge e).1
    rw [distance_symm axes p (G.edge e).2 (G.edge e).1] at vu
    change |D (G.terminal t) (G.edge e).1 - D (G.terminal t) (G.edge e).2| ≤ l e
    dsimp only [D] at *
    apply abs_le.mpr
    constructor <;> linarith only [edge e, uv, vu]
  · intro s t v
    have h := triangle axes p (G.terminal s) v (G.terminal t)
    rw [distance_symm axes p v (G.terminal t)] at h
    exact (separation s t).trans h
  · intro s t e
    have front := triangle axes p (G.terminal s) (G.edge e).1 (G.edge e).2
    have back := triangle axes p (G.terminal s) (G.edge e).2 (G.terminal t)
    rw [distance_symm axes p (G.edge e).2 (G.terminal t)] at back
    unfold fromRoot
    dsimp only [D] at *
    linarith only [separation s t, front, back, edge e]

open OptimizedPricing

/-- Static coordinate list for the two bank sizes. -/
def axes (n m : ℕ) : List (Coordinate n m) :=
  .inl () :: ((List.finRange (n.log2+1)).map (fun b => .inr (.inl b))) ++
    ((List.finRange (m.log2+1)).map (fun b => .inr (.inr b)))

@[simp] theorem axes_length (n m : ℕ) :
    (axes n m).length = 1 + (n.log2+1) + (m.log2+1) := by
  simp [axes]
  omega

private theorem mem_axes (i : Coordinate n m) : i ∈ axes n m := by
  rcases i with ⟨⟩ | (b|b) <;> simp [axes]

def sparseFromRoot (G : Network n m) (φ : Coordinate n m → Fin G.nV → ℚ) :=
  fromRoot G (axes n m) φ

theorem sparseFromRoot_spec (G : Network n m) (l : Fin G.nE → ℚ)
    (φ : Coordinate n m → Fin G.nV → ℚ)
    (ok : FeasiblePrices G (fun e => (l e : ℝ)) (fun i v => (φ i v : ℝ))) :
    RootDistances G l (sparseFromRoot G φ) := by
  obtain ⟨nn,pin,edge⟩ := ok
  dsimp only at nn pin edge
  apply fromRoot_spec
  · intro e
    exact_mod_cast nn e
  · intro i _ e
    exact_mod_cast edge i e
  · intro s t
    obtain ⟨i,eq⟩ := terminalValue_attains s t
    refine ⟨i,mem_axes _,?_⟩
    have bound : (dist s t : ℝ) ≤ |(φ i (G.terminal s) : ℝ) - φ i (G.terminal t)| := by
      rw [pin i s, pin i t]
      exact_mod_cast eq.ge
    exact_mod_cast bound

/-- Dense, read-only tables with the arithmetic work of each entry attached. -/
abbrev Table (n m v : ℕ) :=
  Vector (Vector (ℚ × ℕ) v) n × Vector (Vector (ℚ × ℕ) v) m

def sparseTable (G : Network n m) (φ : Coordinate n m → Fin G.nV → ℚ) :
    Table n m G.nV :=
  let is := axes n m
  let row (t : Terminal n m) := Vector.ofFn fun v =>
    distanceWithWork is φ (G.terminal t) v
  (Vector.ofFn (fun i => row (.inl i)), Vector.ofFn (fun j => row (.inr j)))

def Table.entry {v : ℕ} (tab : Table n m v) (t : Terminal n m) (w : Fin v) : ℚ × ℕ :=
  match t with
  | .inl i => tab.1[i][w]
  | .inr j => tab.2[j][w]

def sparseTableDistance {v : ℕ} (tab : Table n m v) (t : Terminal n m) (w : Fin v) : ℚ :=
  (tab.entry t w).1

private theorem entry_sparseTable (G : Network n m) (φ : Coordinate n m → Fin G.nV → ℚ)
    (t : Terminal n m) (v : Fin G.nV) :
    (sparseTable G φ).entry t v = distanceWithWork (axes n m) φ (G.terminal t) v := by
  cases t <;> simp [Table.entry,sparseTable]

theorem sparseTableDistance_eq (G : Network n m) (φ : Coordinate n m → Fin G.nV → ℚ) :
    sparseTableDistance (sparseTable G φ) = sparseFromRoot G φ := by
  funext t v
  rw [sparseTableDistance,entry_sparseTable]
  exact (distanceWithWork_spec ..).1

/-- Total arithmetic/comparison work to fill the two tables, over all roots
and vertices. Index operations and storing entries do not use field arithmetic. -/
theorem sparseTable_work (G : Network n m) (φ : Coordinate n m → Fin G.nV → ℚ) :
    (∑ t : Terminal n m, ∑ v, ((sparseTable G φ).entry t v).2) ≤
      (n+m) * G.nV * (4 * (1 + (n.log2+1) + (m.log2+1))) := by
  calc
    _ ≤ ∑ _t : Terminal n m, ∑ _v : Fin G.nV, 4 * (axes n m).length := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro v _
      rw [entry_sparseTable]
      exact (distanceWithWork_spec ..).2
    _ = _ := by simp [Terminal, Nat.mul_assoc]

end Multiflow.DoubleClique.CoordinateDistances
