import Multiflow.Model.Duality.DoubleCliqueOptimalPrice

/-! A scalar value query for the positive-edge test in the free double-clique
algorithm. Capacities and edge IDs belong to the original network. The query
uses the integer (doubled) pinned cost, whereas `pinnedCost` is half of it. -/

namespace Multiflow.DoubleClique.Island.EdgePriceQuery

variable {n m : ℕ} {G : Network n m}

def edgeLength (f : Pinned G) (e : Fin G.nE) : ℕ :=
  siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)

def bill (c : Fin G.nE → ℕ) (f : Pinned G) : ℕ :=
  ∑ e, c e * edgeLength f e

/-- Perturb one positive-capacity physical edge. -/
def probe {k : ℕ} (c : Fin k → ℕ) (e : Fin k) (i : Fin k) : ℕ :=
  if i = e then 5 * c i - 1 else 5 * c i

/-- After the shared value `base = W c` is known, this reads one further value. -/
def readPrice {k : ℕ} (W : (Fin k → ℕ) → ℕ) (base : ℕ) (c : Fin k → ℕ) (e : Fin k) : ℕ :=
  5 * base - W (probe c e)

theorem bill_cast (c : Fin G.nE → ℕ) (f : Pinned G) :
    (bill c f : ℝ) = 2 * pinnedCost c f := by
  unfold bill pinnedCost dualCost edgeLength lengthOf
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem edgeLength_le_four (f : Pinned G) (e : Fin G.nE) : edgeLength f e ≤ 4 := by
  unfold edgeLength
  generalize f.val (G.edge e).1 = p
  generalize f.val (G.edge e).2 = q
  cases p <;> cases q <;> simp [siteDist, leftPrice, rightPrice] <;> split_ifs <;> decide

theorem minimum_iff (c : Fin G.nE → ℕ) (f : Pinned G) :
    f ∈ minimizers G c ↔ ∀ h, bill c f ≤ bill c h := by
  rw [mem_minimizers]
  constructor
  · intro hf h
    have le : (bill c f : ℝ) ≤ (bill c h : ℝ) := by
      rw [bill_cast, bill_cast]
      exact mul_le_mul_of_nonneg_left (hf h) (by norm_num)
    exact_mod_cast le
  · intro hf h
    have le : (bill c f : ℝ) ≤ (bill c h : ℝ) := by exact_mod_cast hf h
    rw [bill_cast, bill_cast] at le
    linarith

theorem probe_bill (c : Fin G.nE → ℕ) (e : Fin G.nE) (pos : 0 < c e) (f : Pinned G) :
    bill (probe c e) f + edgeLength f e = 5 * bill c f := by
  classical
  have add (i : Fin G.nE) : probe c e i * edgeLength f i +
      (if i = e then edgeLength f i else 0) = 5 * (c i * edgeLength f i) := by
    by_cases eq : i = e
    · subst i
      simp only [probe, if_pos rfl, if_true]
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega : 5 * c e ≠ 0)]
      exact Nat.mul_assoc _ _ _
    · simp [probe, eq, Nat.mul_assoc]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => add i)
  simpa [bill, Finset.sum_add_distrib, Finset.mul_sum] using total

/-- Every minimizer of the perturbed objective minimizes the old objective and
maximizes the length of the named edge among all old minimizers. -/
theorem probe_minimizer (c : Fin G.nE → ℕ) (e : Fin G.nE) (pos : 0 < c e)
    {f g : Pinned G} (old : f ∈ minimizers G c) (new : g ∈ minimizers G (probe c e)) :
    g ∈ minimizers G c ∧
      ∀ h ∈ minimizers G c, edgeLength h e ≤ edgeLength g e := by
  have before := (minimum_iff c f).mp old
  have after := (minimum_iff (probe c e) g).mp new
  have eq : bill c g = bill c f := by
    have := before g
    have := after f
    have := probe_bill c e pos f
    have := probe_bill c e pos g
    have := edgeLength_le_four g e
    omega
  refine ⟨(minimum_iff c g).mpr (fun h => eq.trans_le (before h)), ?_⟩
  intro h hh
  have eh := (before h).antisymm ((minimum_iff c h).mp hh f)
  have := after h
  have := probe_bill c e pos g
  have := probe_bill c e pos h
  omega

/-- Specification of a scalar oracle for the doubled free optimum. -/
def ExactValue (G : Network n m) (W : (Fin G.nE → ℕ) → ℕ) : Prop :=
  ∀ c, ∃ f ∈ minimizers G c, W c = bill c f

/-- This specification follows from the usual exact optimal multiflow value
oracle and the published pinned duality input, with the normalization made
explicit. -/
theorem exactValue_of_optimal (W : (Fin G.nE → ℕ) → ℕ) (dual : PinnedDuality G)
    (correct : ∀ c (F : Stock G), Optimal G c F → (W c : ℝ) = 2 * value F) :
    ExactValue G W := by
  intro c
  obtain ⟨F,f,hn,hc,eq⟩ := dual (fun e => (c e : ℝ)) (fun e => Nat.cast_nonneg _)
  change value F = pinnedCost c f at eq
  have feasible : Feasible G c F := ⟨hn,hc⟩
  have minCost : f ∈ minimizers G c := (mem_minimizers c f).mpr (fun h =>
    eq ▸ weakDuality (pinned_admissible h.val h.property) feasible)
  have opt : Optimal G c F := ⟨feasible, fun H ok =>
    (weakDuality (pinned_admissible f.val f.property) ok).trans_eq eq.symm⟩
  have cast : (W c : ℝ) = (bill c f : ℝ) := by rw [correct c F opt, bill_cast, eq]
  exact ⟨f, minCost, by exact_mod_cast cast⟩

/-- The one-query answer is the maximal attainable edge length, with a
witness from *any* optimal labeling of the perturbed network. -/
theorem readPrice_correct (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (e : Fin G.nE) (pos : 0 < c e)
    {g : Pinned G} (new : g ∈ minimizers G (probe c e)) :
    g ∈ minimizers G c ∧ readPrice W (W c) c e = edgeLength g e ∧
      ∀ h ∈ minimizers G c, edgeLength h e ≤ edgeLength g e := by
  obtain ⟨f, old, wc⟩ := exactW c
  obtain ⟨q, qmin, wq⟩ := exactW (probe c e)
  obtain ⟨original, largest⟩ := probe_minimizer c e pos old new
  have oldEq := ((minimum_iff c f).mp old g).antisymm ((minimum_iff c g).mp original f)
  have probeEq := ((minimum_iff _ q).mp qmin g).antisymm ((minimum_iff _ g).mp new q)
  have := probe_bill c e pos g
  unfold readPrice
  exact ⟨original, by omega, largest⟩

/-- Thus the executable scalar test returns exactly the support used by the
existing positive-edge cutting and sewing theorems. -/
theorem readPrice_positive_iff (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (e : Fin G.nE) (pos : 0 < c e) :
    0 < readPrice W (W c) c e ↔ 0 < cutLength c e := by
  obtain ⟨g,new,_⟩ := exactW (probe c e)
  obtain ⟨original, read, largest⟩ := readPrice_correct W exactW c e pos new
  rw [read]
  have zero : cutLength c e = 0 ↔ edgeLength g e = 0 := by
    rw [cutLength_zero_iff]
    constructor
    · intro h
      exact (siteDist_eq_zero _ _).mpr (h g original)
    · intro h f hf
      apply (siteDist_eq_zero _ _).mp
      exact Nat.eq_zero_of_le_zero ((largest f hf).trans_eq h)
  omega

/-- Scan a supplied list of physical edge IDs, reusing the base value. The
candidate list can be restricted to ordinary edges by the caller. -/
def scan {k : ℕ} (W : (Fin k → ℕ) → ℕ) (c : Fin k → ℕ) (edges : List (Fin k)) :
    List (Fin k) :=
  let base := W c
  edges.filter fun e => decide (0 < c e) && decide (0 < readPrice W base c e)

theorem mem_scan (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (edges : List (Fin G.nE)) (e : Fin G.nE) :
    e ∈ scan W c edges ↔ e ∈ edges ∧ 0 < c e ∧ 0 < cutLength c e := by
  by_cases pos : 0 < c e
  · simp [scan, pos, readPrice_positive_iff W exactW c e pos]
  · simp [scan, pos]

/-- A positive answer marks exactly the edges saturated in every optimal
real flow. A single optimal stock witnesses strict slack simultaneously on
all unmarked positive-capacity edges. -/
theorem flow_classification (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (dual : PinnedDuality G) (c : Fin G.nE → ℕ) :
    (∀ e, 0 < c e → 0 < readPrice W (W c) c e →
      ∀ F : Stock G, Optimal G c F → load F e = (c e : ℝ)) ∧
    ∃ F : Stock G, Optimal G c F ∧
      ∀ e, 0 < c e → readPrice W (W c) c e = 0 → load F e < (c e : ℝ) := by
  constructor
  · intro e pos marked F opt
    obtain ⟨g,new,_⟩ := exactW (probe c e)
    obtain ⟨old, read, _⟩ := readPrice_correct W exactW c e pos new
    have positive : 0 < edgeLength g e := read ▸ marked
    have hp : (0 : ℝ) < (edgeLength g e : ℝ) := by exact_mod_cast positive
    exact full_of_positive_price (pinned_admissible g.val g.property) opt.1
      (tight_at_minimizer c dual opt old) (div_pos hp (by norm_num))
  · obtain ⟨_,_,F,opt,_,slack⟩ := all_minimizers_price c dual
    refine ⟨F,opt,fun e pos zero => slack e pos ?_⟩
    have iff := readPrice_positive_iff W exactW c e pos
    omega

end Multiflow.DoubleClique.Island.EdgePriceQuery
