import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Edge count after full-lane cancellation. A full outgoing lane at an
ordinary vertex is paired with an incoming full lane of the same class.
Only excess outgoing lanes can start shortcuts there. -/
namespace Multiflow.DoubleClique.LaneCount

variable {n m k : ℕ} {G : Network n m}

abbrev Channel (k : ℕ) := Fin k × Bool
abbrev Cell (G : Network n m) (k : ℕ) := Fin G.nE × Channel k
abbrev Port (G : Network n m) (k : ℕ) := Fin G.nV × Fin k

def source (G : Network n m) (a : Cell G k) : Port G k :=
  (if a.2.2 then (G.edge a.1).2 else (G.edge a.1).1, a.2.1)

def target (G : Network n m) (a : Cell G k) : Port G k :=
  (if a.2.2 then (G.edge a.1).1 else (G.edge a.1).2, a.2.1)

def whole (x : ℚ) : ℕ := ⌊x⌋₊

def remainder (x : ℚ) : ℚ := x - whole x

private theorem rem_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ remainder x :=
  sub_nonneg.mpr (Nat.floor_le hx)

private theorem rem_lt_one (x : ℚ) : remainder x < 1 := by
  have h := Nat.lt_floor_add_one x
  unfold remainder whole; linarith

/-- Group the loads by the physical endpoint and class. -/
def groupBy {ι α R : Type} [Fintype ι] [DecidableEq α] [AddCommMonoid R]
    (key : ι → α) (f : ι → R) (a : α) : R :=
  ∑ i, if key i = a then f i else 0

private theorem total_groups {ι α R : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    [AddCommMonoid R] (key : ι → α) (f : ι → R) :
    ∑ a, groupBy key f a = ∑ i, f i := by
  unfold groupBy
  rw [Finset.sum_comm]
  simp

private theorem group_nonneg {ι α : Type} [Fintype ι] [DecidableEq α]
    (key : ι → α) (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i) (a : α) : 0 ≤ groupBy key f a :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hf]

private theorem group_decompose {ι α : Type} [Fintype ι] [DecidableEq α]
    (key : ι → α) (f : ι → ℚ) (a : α) :
    groupBy key f a = ((groupBy key (fun i => whole (f i)) a : ℕ) : ℚ) +
      groupBy key (fun i => remainder (f i)) a := by
  unfold groupBy remainder
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : key i = a <;> simp [h]

def shared (capacity : Fin G.nE → ℕ) (f : Cell G k → ℚ) (e : Fin G.nE) : ℕ :=
  capacity e - ∑ j, whole (f (e,j))

/-- After allocating the full lanes, each physical edge keeps at most
2k+1 shared copies. The strict two-unit cap is used only here. -/
theorem shared_edge (capacity : Fin G.nE → ℕ) (f : Cell G k → ℚ) (e : Fin G.nE)
    (nonneg : ∀ j, 0 ≤ f (e,j)) (fits : (∑ j, f (e,j)) ≤ capacity e)
    (tight : (capacity e : ℚ) < (∑ j, f (e,j)) + 2) :
    shared capacity f e ≤ 2*k + 1 := by
  have floorFits : (∑ j, whole (f (e,j))) ≤ capacity e := by
    exact_mod_cast (Finset.sum_le_sum fun j _ => Nat.floor_le (nonneg j)).trans fits
  have fracs : (∑ j, remainder (f (e,j))) ≤ (2*k : ℕ) := by
    calc
      _ ≤ ∑ _j : Channel k, (1 : ℚ) := Finset.sum_le_sum fun j _ => (rem_lt_one _).le
      _ = _ := by simp [Channel, Nat.mul_comm, mul_comm]
  have parts : (∑ j, f (e,j)) = ((∑ j, whole (f (e,j)) : ℕ) : ℚ) +
      ∑ j, remainder (f (e,j)) := by
    simp [remainder, Finset.sum_sub_distrib, Nat.cast_sum]
  have lt : (shared capacity f e : ℚ) < (2*k+2 : ℕ) := by
    rw [shared, Nat.cast_sub floorFits]
    push_cast at *
    linarith
  have : shared capacity f e < 2*k+2 := by exact_mod_cast lt
  omega

/-- Zipping the ordered arrival and departure lists consumes one outgoing
lane per pair, even when there are more arrivals than departures. -/
theorem unpaired_after_zip {α β : Type} (incoming : List α) (outgoing : List β) :
    outgoing.length - (incoming.zip outgoing).length = outgoing.length - incoming.length := by
  rw [List.length_zip]
  omega

/-- These are the unpaired outgoing full lanes, i.e. the only possible
shortcut starts. Terminal lanes are never paired. -/
def starts (terminal : Fin G.nV → Bool) (f : Cell G k → ℚ) (a : Port G k) : ℕ :=
  let outgo := groupBy (source G) (fun i => whole (f i)) a
  let income := groupBy (target G) (fun i => whole (f i)) a
  if terminal a.1 then outgo else outgo - income

theorem ordinary_starts (terminal : Fin G.nV → Bool) (f : Cell G k → ℚ)
    (nonneg : ∀ i, 0 ≤ f i) (a : Port G k) (ordinary : terminal a.1 = false)
    (conservation : groupBy (source G) f a = groupBy (target G) f a) :
    (starts terminal f a : ℚ) ≤ groupBy (target G) (fun i => remainder (f i)) a := by
  have hd := group_decompose (source G) f a
  have ha := group_decompose (target G) f a
  have dpos := group_nonneg (source G) _ (fun i => rem_nonneg (nonneg i)) a
  have apos := group_nonneg (target G) _ (fun i => rem_nonneg (nonneg i)) a
  simp only [starts, ordinary, Bool.false_eq_true, ↓reduceIte]
  by_cases le : groupBy (target G) (fun i => whole (f i)) a ≤
      groupBy (source G) (fun i => whole (f i)) a
  · rw [Nat.cast_sub le]; linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; exact apos

/-- Each tail has a terminal source and weight at most one. Charging the
terminal ports to those sources counts each tail once. -/
theorem total_starts {h : ℕ} (terminal : Fin G.nV → Bool) (f : Cell G k → ℚ)
    (nonneg : ∀ i, 0 ≤ f i) (owner : Fin h → Port G k) (weight : Fin h → ℚ)
    (bounds : ∀ p, 0 ≤ weight p ∧ weight p ≤ 1)
    (conservation : ∀ a, terminal a.1 = false → groupBy (source G) f a = groupBy (target G) f a)
    (origins : ∀ a, terminal a.1 = true → groupBy (source G) f a = groupBy owner weight a) :
    (∑ a, starts terminal f a) ≤ 2*k*G.nE+h := by
  have each (a : Port G k) : (starts terminal f a : ℚ) ≤
      groupBy (target G) (fun i => remainder (f i)) a + groupBy owner weight a := by
    have fpos := group_nonneg (target G) _ (fun i => rem_nonneg (nonneg i)) a
    have wpos := group_nonneg owner weight (fun p => (bounds p).1) a
    cases eq : terminal a.1 with
    | false => have := ordinary_starts terminal f nonneg a eq (conservation a eq); linarith
    | true =>
      have parts := group_decompose (source G) f a
      have pos := group_nonneg (source G) _ (fun i => rem_nonneg (nonneg i)) a
      have startsHere := origins a eq
      simp only [starts, eq, ↓reduceIte]
      linarith
  have r := Finset.sum_le_sum (s := Finset.univ) (fun a _ => each a)
  rw [Finset.sum_add_distrib, total_groups, total_groups] at r
  have fracBound : (∑ i, remainder (f i)) ≤ (2*k*G.nE : ℕ) := by
    calc
      _ ≤ ∑ _i : Cell G k, (1 : ℚ) := Finset.sum_le_sum fun _ _ => (rem_lt_one _).le
      _ = _ := by simp [Cell, Channel, mul_assoc, mul_left_comm, mul_comm]
  have tailBound : (∑ p, weight p) ≤ (h : ℚ) := by
    calc
      _ ≤ ∑ _p : Fin h, (1 : ℚ) := Finset.sum_le_sum (fun p _ => (bounds p).2)
      _ = _ := by simp
  have result := r.trans (add_le_add fracBound tailBound)
  exact_mod_cast result

/-- A shortcut is tested once at its unpaired starting lane. The walk may
discard a same-endpoint chain. Pure cycles never have a start. -/
def reducedEdgeCount (capacity : Fin G.nE → ℕ) (terminal : Fin G.nV → Bool)
    (f : Cell G k → ℚ) (keep : (a : Port G k) → Fin (starts terminal f a) → Bool) : ℕ :=
  (∑ e, shared capacity f e) +
    ∑ a, ((List.finRange (starts terminal f a)).filter (keep a)).length

/-- The unit graph retained after full-lane cancellation has at most
(4k+1)m+h edges (m physical edges, k classes, h fractional paths). -/
theorem reducedEdgeCount_le {h : ℕ} (capacity : Fin G.nE → ℕ) (terminal : Fin G.nV → Bool)
    (f : Cell G k → ℚ) (nonneg : ∀ i, 0 ≤ f i)
    (fits : ∀ e, (∑ j, f (e,j)) ≤ capacity e)
    (tight : ∀ e, (capacity e : ℚ) < (∑ j, f (e,j)) + 2)
    (owner : Fin h → Port G k) (weight : Fin h → ℚ)
    (bounds : ∀ p, 0 ≤ weight p ∧ weight p ≤ 1)
    (conservation : ∀ a, terminal a.1 = false → groupBy (source G) f a = groupBy (target G) f a)
    (origins : ∀ a, terminal a.1 = true → groupBy (source G) f a = groupBy owner weight a)
    (keep : (a : Port G k) → Fin (starts terminal f a) → Bool) :
    reducedEdgeCount capacity terminal f keep ≤ (4*k+1)*G.nE+h := by
  have allShared : (∑ e, shared capacity f e) ≤ (2*k+1)*G.nE := by
    calc
      _ ≤ ∑ _ : Fin G.nE, (2*k+1) := Finset.sum_le_sum fun e _ =>
        shared_edge capacity f e (fun j => nonneg (e,j)) (fits e) (tight e)
      _ = _ := by simp [Nat.mul_comm]
  have kept (a : Port G k) : ((List.finRange (starts terminal f a)).filter (keep a)).length ≤
      starts terminal f a := by simpa using List.length_filter_le (keep a) (List.finRange _)
  have slots := Finset.sum_le_sum (s := Finset.univ) (fun a _ => kept a)
  have chains := slots.trans (total_starts terminal f nonneg owner weight bounds conservation origins)
  unfold reducedEdgeCount
  calc
    _ ≤ (2*k+1)*G.nE + (2*k*G.nE+h) := Nat.add_le_add allShared chains
    _ = _ := by ring

end Multiflow.DoubleClique.LaneCount
