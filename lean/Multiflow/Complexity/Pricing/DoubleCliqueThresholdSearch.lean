import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPin

/-! Executable common-threshold rounding. Each vertex supplies at most two
positive rational candidates. Each candidate is scored once on physical edges. -/
namespace Multiflow.DoubleClique.Threshold
open Island

structure RatPoint (n m : ℕ) where
  i : Fin n
  j : Fin m
  x : ℚ
  y : ℚ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hxy : x + y ≤ 1

variable {n m : ℕ}

noncomputable def RatPoint.real (p : RatPoint n m) : Point n m :=
  ⟨p.i, p.j, p.x, p.y, by exact_mod_cast p.hx, by exact_mod_cast p.hy,
    by exact_mod_cast p.hxy⟩

def RatPoint.round (p : RatPoint n m) (t : ℚ) : Site n m :=
  if t ≤ p.x - p.y then .left p.i
  else if t ≤ p.y - p.x then .right p.j
  else if t ≤ p.x + p.y then .midpoint p.i p.j
  else .center

theorem RatPoint.round_cast (p : RatPoint n m) (t : ℚ) :
    p.real.round (t : ℝ) = p.round t := by
  simp [Point.round, RatPoint.round, RatPoint.real, ← Rat.cast_sub, ← Rat.cast_add]

/-- Retain duplicate breakpoints, since neither sorting nor deduplication
is needed to obtain the minimum. Zero must be discarded to pin terminals. -/
def candidates {v : ℕ} (P : Fin v → RatPoint n m) : List ℚ :=
  (((List.finRange v).map fun u => (P u).x + (P u).y) ++
    ((List.finRange v).map fun u => |(P u).x - (P u).y|)).filter (fun t => 0 < t)

theorem candidates_length {v : ℕ} (P : Fin v → RatPoint n m) :
    (candidates P).length ≤ 2 * v := by
  unfold candidates
  exact (List.length_filter_le ..).trans (by simp; omega)

private theorem mem_candidates {v : ℕ} (P : Fin v → RatPoint n m) (t : ℚ) :
    t ∈ candidates P ↔ 0 < t ∧ ∃ u, (P u).x + (P u).y = t ∨ |(P u).x - (P u).y| = t := by
  simp [candidates, or_comm, and_comm, exists_or, and_or_left]

theorem in_unit_interval {v : ℕ} (P : Fin v → RatPoint n m) {t : ℚ}
    (h : t = 1 ∨ t ∈ candidates P) : 0 < t ∧ t ≤ 1 := by
  rcases h with rfl | h
  · norm_num
  obtain ⟨pos, u, h | h⟩ := (mem_candidates P t).mp h
  · exact ⟨pos, h ▸ (P u).hxy⟩
  · refine ⟨pos, h ▸ abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith only [(P u).hx, (P u).hy, (P u).hxy]

theorem rational_break {v : ℕ} (P : Fin v → RatPoint n m) {t : ℝ}
    (h : t ∈ breaks (fun u => (P u).real)) :
    ∃ q : ℚ, (q : ℝ) = t ∧ (q = 1 ∨ q ∈ candidates P) := by
  classical
  rcases Finset.mem_insert.mp h with rfl | h
  · exact ⟨1, by norm_num, Or.inl rfl⟩
  obtain ⟨hm, pos⟩ := Finset.mem_filter.mp h
  rcases Finset.mem_union.mp hm with hm | hm <;>
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  · rw [abs_of_nonneg (add_nonneg (P u).real.hx (P u).real.hy)] at *
    refine ⟨(P u).x + (P u).y, by simp [RatPoint.real], Or.inr ((mem_candidates _ _).mpr
      ⟨?_, u, Or.inl rfl⟩)⟩
    change 0 < ((P u).x : ℝ) + ((P u).y : ℝ) at pos
    exact_mod_cast pos
  · refine ⟨|(P u).x - (P u).y|, by simp [RatPoint.real], Or.inr ((mem_candidates _ _).mpr
      ⟨?_, u, Or.inr rfl⟩)⟩
    change 0 < |((P u).x : ℝ) - ((P u).y : ℝ)| at pos
    exact_mod_cast pos

/-- Scores use the doubled lengths of the pinned metric and integer capacities. -/
def score (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ) (t : ℚ) : ℕ :=
  ∑ e, siteDist ((P (G.edge e).1).round t) ((P (G.edge e).2).round t) * c e

structure ScoredThreshold where
  θ : ℚ
  cost : ℕ
  evaluations : ℕ

private def minimum (f : ℚ → ℕ) : List ℚ → ScoredThreshold
  | [] => ⟨1, f 1, 1⟩
  | q :: qs =>
    let best := minimum f qs
    let cost := f q
    if cost < best.cost then ⟨q, cost, best.evaluations + 1⟩
    else ⟨best.θ, best.cost, best.evaluations + 1⟩

private theorem minimum_spec (f : ℚ → ℕ) (qs : List ℚ) :
    let b := minimum f qs
    (b.θ = 1 ∨ b.θ ∈ qs) ∧ b.cost = f b.θ ∧
    (∀ t, t = 1 ∨ t ∈ qs → b.cost ≤ f t) ∧ b.evaluations = qs.length + 1 := by
  induction qs with
  | nil => simp [minimum]
  | cons q qs ih =>
    obtain ⟨mem, value, least, count⟩ := ih
    simp only [minimum]
    split
    next cheap =>
      refine ⟨Or.inr List.mem_cons_self, rfl, ?_, by simp [count]⟩
      intro t ht
      rcases ht with rfl | ht
      · exact cheap.le.trans (least _ (Or.inl rfl))
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact cheap.le.trans (least _ (Or.inr ht))
    next keep =>
      refine ⟨mem.imp_right (List.mem_cons_of_mem q), value, ?_, by simp [count]⟩
      intro t ht
      rcases ht with rfl | ht
      · exact least _ (Or.inl rfl)
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_of_not_gt keep
      · exact least _ (Or.inr ht)

def searchCounted (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ) :=
  minimum (score G P c) (candidates P)

def search (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ) : ℚ :=
  (searchCounted G P c).θ

theorem search_minimum (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ) :
    let b := searchCounted G P c
    (b.θ = 1 ∨ b.θ ∈ candidates P) ∧ b.cost = score G P c b.θ ∧
    ∀ t, t = 1 ∨ t ∈ candidates P → b.cost ≤ score G P c t := by
  obtain ⟨mem, val, least, _⟩ := minimum_spec (score G P c) (candidates P)
  exact ⟨mem, val, least⟩

/-- Each evaluation reads one summand per physical edge. This counts even
repeated breakpoints and the initial candidate 1. -/
theorem search_edge_terms (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ) :
    (searchCounted G P c).evaluations * G.nE ≤ (2 * G.nV + 1) * G.nE := by
  have h := (minimum_spec (score G P c) (candidates P)).2.2.2
  exact Nat.mul_le_mul_right _ (h.le.trans (Nat.add_le_add_right (candidates_length P) 1))

/-- Each branch test in `round` uses one rational addition or subtraction and
one comparison. Constructor dispatch and indexed reads are free in this count. -/
def RatPoint.roundOps (p : RatPoint n m) (t : ℚ) : ℕ :=
  if t ≤ p.x - p.y then 2 else if t ≤ p.y - p.x then 4 else 6

theorem RatPoint.roundOps_le (p : RatPoint n m) (t : ℚ) : p.roundOps t ≤ 6 := by
  unfold RatPoint.roundOps
  split_ifs <;> decide

/-- Per summand charge both calls to `round`, at most two branch-index
comparisons in `siteDist`, a multiplication, and the sum accumulator. -/
def scoreOps (G : Network n m) (P : Fin G.nV → RatPoint n m) (t : ℚ) : ℕ :=
  ∑ e, ((P (G.edge e).1).roundOps t + (P (G.edge e).2).roundOps t + 4)

theorem scoreOps_le (G : Network n m) (P : Fin G.nV → RatPoint n m) (t : ℚ) :
    scoreOps G P t ≤ 16 * G.nE := by
  calc
    _ ≤ ∑ _ : Fin G.nE, 16 := Finset.sum_le_sum fun e _ => by
      have left := (P (G.edge e).1).roundOps_le t
      have right := (P (G.edge e).2).roundOps_le t
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- The candidate generator uses at most six scalar operations per vertex
(sum, difference, absolute-value comparison and negation, two positivity
tests). The scored minimum compares each remaining score with the incumbent
once, and includes a separate score for threshold one. Indexed access to the
given points, edge endpoints and capacities is assumed. -/
def searchOps (G : Network n m) (P : Fin G.nV → RatPoint n m) : ℕ :=
  6 * G.nV + scoreOps G P 1 + ((candidates P).map fun t => scoreOps G P t + 1).sum

theorem searchOps_le (G : Network n m) (P : Fin G.nV → RatPoint n m) :
    searchOps G P ≤ 6 * G.nV + (2 * G.nV + 1) * (16 * G.nE + 1) := by
  have rows (ts : List ℚ) :
      (ts.map fun t => scoreOps G P t + 1).sum ≤ ts.length * (16 * G.nE + 1) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have row := scoreOps_le G P t
      omega
  have repeated := (rows (candidates P)).trans
    (Nat.mul_le_mul_right _ (candidates_length P))
  unfold searchOps
  rw [Nat.add_mul, Nat.one_mul]
  have first := scoreOps_le G P 1
  omega

private theorem half_score (G : Network n m) (P : Fin G.nV → RatPoint n m)
    (c : Fin G.nE → ℕ) (t : ℚ) :
    (∑ e, lengthOf (G:=G) (fun v => (P v).round t) e * (c e : ℝ)) = (score G P c t : ℝ) / 2 := by
  unfold score lengthOf
  push_cast
  rw [div_eq_mul_inv (∑ _, _), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem search_spec (G : Network n m) (P : Fin G.nV → RatPoint n m) (c : Fin G.nE → ℕ)
    (l : Fin G.nE → ℝ)
    (short : ∀ e, (P (G.edge e).1).real.gap (P (G.edge e).2).real ≤ l e)
    (pins : ∀ t θ, 0 < θ → θ ≤ 1 → (P (G.terminal t)).real.round θ = natural t) :
    0 < search G P c ∧ search G P c ≤ 1 ∧
    (∀ t, (P (G.terminal t)).round (search G P c) = natural t) ∧
    (∑ e, lengthOf (G:=G) (fun v => (P v).round (search G P c)) e * (c e : ℝ)) ≤
      ∑ e, l e * (c e : ℝ) := by
  obtain ⟨mem, value, least, _⟩ := minimum_spec (score G P c) (candidates P)
  obtain ⟨pos, hi⟩ := in_unit_interval P mem
  refine ⟨pos, hi, ?_, ?_⟩
  · intro t
    rw [← RatPoint.round_cast]
    exact pins t _ (by exact_mod_cast pos) (by exact_mod_cast hi)
  · obtain ⟨θ, hθ, _, _, f, hf, bound⟩ :=
      exists_pinned_break_of_gap G (fun v => (P v).real) (fun e => (c e : ℝ)) l
        (fun _ => Nat.cast_nonneg _) short pins
    obtain ⟨q, rfl, hq⟩ := rational_break P hθ
    have eq : f.val = fun v => (P v).round q :=
      funext fun v => (hf v).trans ((P v).round_cast q)
    rw [eq, half_score] at bound
    have h : score G P c (search G P c) ≤ score G P c q := value ▸ least q hq
    rw [half_score]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)).trans bound

end Multiflow.DoubleClique.Threshold
