import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! Final assembly for the free weighted double-clique algorithm on the original
physical edges. One record holds the integral paths reserved from a generator,
its feasible fractional tail, and the grid paths returned for its residual
capacity. The code multiplies integer path counts, without expanding a generator
into a list of copies. -/
namespace Multiflow.DoubleClique.GeneratorAssembly

variable {n m : ℕ} {G : Network n m}

/-- Each count is a number of units of the chosen grid. -/
abbrev Counts (G : Network n m) := List (Route G × ℕ)

def multiply (a : ℕ) (ps : Counts G) : Counts G :=
  ps.map fun p => (p.1, a * p.2)

noncomputable def interpret (k : ℕ) (ps : Counts G) : Stock G :=
  ps.map fun p => (p.1, (p.2 : ℝ) / k)

structure Generator (G : Network n m) where
  copies : ℕ
  reserved : Counts G
  capacity : Fin G.nE → ℕ
  tail : Stock G
  solution : Counts G

/-- Integer operations on the actual output paths. Reserved paths use whole
units, whereas residual paths already use units of the target grid. -/
def assemble (k : ℕ) : List (Generator G) → Counts G
  | [] => []
  | g :: gs => multiply (g.copies*k) g.reserved ++
      multiply g.copies g.solution ++ assemble k gs

theorem grid_interpret (k : ℕ) (hk : 0 < k) (ps : Counts G) :
    OnGrid k (interpret k ps) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  refine ⟨q.2, ?_⟩
  change (k:ℝ) * ((q.2:ℝ) / k) = q.2
  rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)]

theorem nonneg_interpret (k : ℕ) (ps : Counts G) :
    ∀ p ∈ interpret k ps, 0 ≤ p.2 := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  change 0 ≤ (q.2 : ℝ) / k
  positivity

/-- Apply a path statistic to the doubly weighted records, before summation. -/
private theorem measure_multiply (f : Route G → ℝ) (k a : ℕ) (ps : Counts G) :
    ((interpret k (multiply a ps)).map (fun p => f p.1 * p.2)).sum =
      a * ((interpret k ps).map (fun p => f p.1 * p.2)).sum := by
  induction ps with
  | nil => simp [interpret, multiply]
  | cons q qs ih =>
    simp only [multiply, interpret, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add, Nat.cast_mul]
    ring

private theorem measure_whole (f : Route G → ℝ) (k : ℕ) (hk : 0 < k) (ps : Counts G) :
    (k : ℝ) * ((interpret k ps).map (fun p => f p.1 * p.2)).sum =
      ((interpret 1 ps).map (fun p => f p.1 * p.2)).sum := by
  induction ps with
  | nil => simp [interpret]
  | cons q qs ih =>
    simp only [interpret, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, Nat.cast_one, div_one]
    have nz : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mul_left_comm, mul_comm (k:ℝ), div_mul_cancel₀ _ nz]

private theorem measure_assemble (f : Route G → ℝ) (k : ℕ) (hk : 0 < k)
    (gs : List (Generator G)) :
    ((interpret k (assemble k gs)).map (fun p => f p.1 * p.2)).sum =
      (gs.map fun g => (g.copies : ℝ) *
        (((interpret 1 g.reserved).map (fun p => f p.1 * p.2)).sum +
         ((interpret k g.solution).map (fun p => f p.1 * p.2)).sum)).sum := by
  induction gs with
  | nil => simp [assemble, interpret]
  | cons g gs ih =>
    unfold assemble
    simp only [interpret, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    change (((interpret k (multiply (g.copies*k) g.reserved)).map _).sum +
      ((interpret k (multiply g.copies g.solution)).map _).sum) +
      ((interpret k (assemble k gs)).map _).sum = _
    rw [ih, measure_multiply, measure_multiply, Nat.cast_mul, mul_assoc,
      measure_whole f k hk, mul_add]
    rfl

private theorem load_as_measure (F : Stock G) (e : Fin G.nE) :
    load F e = (F.map fun p => (if p.1.uses e then (1:ℝ) else 0) * p.2).sum := by
  unfold load
  congr 1
  apply List.map_congr_left
  intro p _
  split <;> simp

theorem load_assemble (k : ℕ) (hk : 0 < k) (gs : List (Generator G)) (e : Fin G.nE) :
    load (interpret k (assemble k gs)) e =
      (gs.map fun g => (g.copies : ℝ) *
        (load (interpret 1 g.reserved) e + load (interpret k g.solution) e)).sum := by
  simp_rw [load_as_measure]
  exact measure_assemble (fun p => if p.uses e then 1 else 0) k hk gs

theorem value_assemble (k : ℕ) (hk : 0 < k) (gs : List (Generator G)) :
    value (interpret k (assemble k gs)) =
      (gs.map fun g => (g.copies : ℝ) *
        (value (interpret 1 g.reserved) + value (interpret k g.solution))).sum :=
  measure_assemble (fun p => (dist p.src p.dst : ℝ)) k hk gs

private theorem sum_le {α : Type*} {f g : α → ℝ}
    (xs : List α) (le : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact add_le_add (le a List.mem_cons_self) (ih fun b hb => le b (List.mem_cons_of_mem _ hb))

/-- A compact input optimum supplies the benchmark. Decomposition preserves its
value as reserved paths plus fractional tails; it may leave unused capacity.
Solving each residual on the target grid and multiplying its counts therefore
returns an optimal grid stock on the original graph. -/
theorem assemble_correct (k : ℕ) (hk : 0 < k) (gs : List (Generator G))
    (c : Fin G.nE → ℕ) (initial : Stock G) (best : Optimal G c initial)
    (budget : ∀ e, (gs.map fun g => (g.copies : ℝ) *
      (load (interpret 1 g.reserved) e + g.capacity e)).sum ≤ c e)
    (benchmark : value initial = (gs.map fun g => (g.copies : ℝ) *
      (value (interpret 1 g.reserved) + value g.tail)).sum)
    (tails : ∀ g ∈ gs, Feasible G g.capacity g.tail)
    (solved : ∀ g ∈ gs, Optimal G g.capacity (interpret k g.solution)) :
    Optimal G c (interpret k (assemble k gs)) ∧ OnGrid k (interpret k (assemble k gs)) := by
  refine ⟨⟨⟨nonneg_interpret _ _, fun e => ?_⟩, fun F hF => ?_⟩, grid_interpret k hk _⟩
  · rw [load_assemble k hk]
    apply le_trans _ (budget e)
    apply sum_le
    intro g hg
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left ((solved g hg).1.2 e) _) (Nat.cast_nonneg _)
  · apply (best.2 F hF).trans
    rw [benchmark, value_assemble k hk]
    apply sum_le
    intro g hg
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left ((solved g hg).2 _ (tails g hg)) _) (Nat.cast_nonneg _)


/-- On unrestricted capacities, the constructor calls the Euler core with
doubled capacities. Exactly the same original-edge records are returned,
interpreting each count on the twice finer grid. -/
theorem from_doubled (k : ℕ) (hk : 0 < k) (c : Fin G.nE → ℕ) (ps : Counts G)
    (solved : Optimal G (doubleCapacity (G := G) c) (interpret k ps)) :
    Optimal G c (interpret (2*k) ps) ∧ OnGrid (2*k) (interpret (2*k) ps) := by
  constructor
  · have same : interpret (2*k) ps = scale (1/2) (interpret k ps) := by
      unfold interpret scale
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      refine Prod.ext rfl ?_
      change (p.2 : ℝ) / ((2*k : ℕ) : ℝ) = 1/2 * ((p.2 : ℝ) / k)
      push_cast
      rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [same]
    exact optimal_half solved
  · exact grid_interpret _ (by omega) _

end Multiflow.DoubleClique.GeneratorAssembly
