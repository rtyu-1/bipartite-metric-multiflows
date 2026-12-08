import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Optimization.Pricing.DoubleCliqueResidualQuerySize
import Multiflow.Model.Duality.DoubleCliquePrice
import Mathlib.Algebra.Order.Floor.Div

/-! Reserve whole paths from a rational optimal generator.  Only the tail is
sent to the bounded solver.  The capacity used there is the least integer
above its load with the required residual parity. -/
namespace Multiflow.DoubleClique.ReserveCore

open GeneratorAssembly RawPaths SimpleQueryCount
variable {n m : ℕ} {G : Network n m}

def whole (d : ℕ) (ps : Counts G) : Counts G := ps.map fun a => (a.1, a.2 / d)
def tails (d : ℕ) (ps : Counts G) : Counts G := ps.map fun a => (a.1, a.2 % d)

def available (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (e : Fin G.nE) :=
  c e - loadUnits (whole d ps) e

/-- This arithmetic is applied to the path counts of a generator. -/
def core (d : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) : ℕ :=
  let q := (loadUnits (tails d ps) e) ⌈/⌉ d
  if q % 2 = (parity e).val then q else q+1

private theorem splitUnits (d : ℕ) (ps : Counts G) (e : Fin G.nE) :
    loadUnits ps e = d * loadUnits (whole d ps) e + loadUnits (tails d ps) e := by
  induction ps with
  | nil => simp [loadUnits,whole,tails]
  | cons p ps ih =>
    change (if p.1.uses e then p.2 else 0) + loadUnits ps e =
      d * ((if p.1.uses e then p.2 / d else 0) + loadUnits (whole d ps) e) +
        ((if p.1.uses e then p.2 % d else 0) + loadUnits (tails d ps) e)
    by_cases used : p.1.uses e = true
    · simp only [if_pos used, Nat.mul_add, ih]
      conv_lhs => lhs; rw [← Nat.div_add_mod p.2 d]
      ring
    · simpa [used] using ih

private theorem splitReward (d : ℕ) (ps : Counts G) :
    rewardUnits ps = d * rewardUnits (whole d ps) + rewardUnits (tails d ps) := by
  induction ps with
  | nil => simp [rewardUnits,whole,tails]
  | cons p ps ih =>
    simp only [rewardUnits,whole,tails,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    have h := congrArg (dist p.1.src p.1.dst * ·) (Nat.div_add_mod p.2 d)
    simp only [Nat.mul_add] at h ⊢
    rw [← h]
    ring

private theorem splitReal (a b t d : ℕ) (hd : 0 < d) (h : a = d*b+t) :
    (a : ℝ)/d = b+(t:ℝ)/d := by
  subst a
  push_cast
  rw [add_div, mul_comm (d:ℝ), mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)]

theorem split_load (d : ℕ) (hd : 0 < d) (ps : Counts G) (e : Fin G.nE) :
    load (interpret d ps) e = load (interpret 1 (whole d ps)) e + load (interpret d (tails d ps)) e := by
  simpa only [load_interpret,Nat.cast_one,div_one] using splitReal _ _ _ d hd (splitUnits d ps e)

theorem split_value (d : ℕ) (hd : 0 < d) (ps : Counts G) :
    value (interpret d ps) = value (interpret 1 (whole d ps)) + value (interpret d (tails d ps)) := by
  simpa only [value_interpret,Nat.cast_one,div_one] using splitReal _ _ _ d hd (splitReward d ps)

private theorem whole_fits {c : Fin G.nE → ℕ} {d : ℕ} (hd : 0 < d) {ps : Counts G}
    (fits : Feasible G c (interpret d ps)) (e : Fin G.nE) : loadUnits (whole d ps) e ≤ c e := by
  have h := fits.2 e
  rw [split_load d hd, load_interpret, Nat.cast_one, div_one, load_interpret] at h
  have h₀ : 0 ≤ (loadUnits (tails d ps) e : ℝ)/d := by positivity
  exact_mod_cast (show (loadUnits (whole d ps) e : ℝ) ≤ (c e : ℝ) by linarith)

private theorem total_capacity {c : Fin G.nE → ℕ} {d : ℕ} (hd : 0 < d) {ps : Counts G}
    (fits : Feasible G c (interpret d ps)) (e : Fin G.nE) :
    load (interpret 1 (whole d ps)) e + available c d ps e = (c e : ℝ) := by
  rw [load_interpret, Nat.cast_one, div_one, available, Nat.cast_sub (whole_fits hd fits e)]
  ring

theorem tail_optimal {c : Fin G.nE → ℕ} {d : ℕ} (hd : 0 < d) {ps : Counts G}
    (opt : Optimal G c (interpret d ps)) : Optimal G (available c d ps) (interpret d (tails d ps)) := by
  refine ⟨⟨nonneg_interpret _ _, fun e => ?_⟩, ?_⟩
  · have h := opt.1.2 e
    rw [split_load d hd] at h
    linarith only [h,total_capacity hd opt.1 e]
  · intro H valid
    let R := interpret 1 (whole d ps)
    have fits : Feasible G c (R ++ H) := by
      refine ⟨fun a ha => (List.mem_append.mp ha).elim (nonneg_interpret 1 _ a) (valid.1 a), fun e => ?_⟩
      rw [show load (R ++ H) e = load R e + load H e by simp [load]]
      exact (add_le_add_left (valid.2 e) _).trans_eq (total_capacity hd opt.1 e)
    have h := opt.2 _ fits
    rw [show value (R ++ H) = value R + value H by simp [value], split_value d hd] at h
    exact le_of_add_le_add_left h

open private tick ends degree_eq count_edges walk_ends from Multiflow.Optimization.Pricing.DoubleCliqueResidualQuerySize

private theorem route_even (p : Route G) (v : Fin G.nV) (ordinary : ∀ t, v ≠ G.terminal t) :
    Even (degree G (fun e => if p.uses e then 1 else 0) v) := by
  have count (e : Fin G.nE) :
      (if p.uses e then 1 else 0) = (p.steps.map Prod.fst).count e := by
    by_cases h : e ∈ p.steps.map Prod.fst
    · have one := List.count_eq_one_of_mem (edges_nodup _ p.walksTo p.simple) h
      simp [Route.uses, h, one]
    · simp [Route.uses, h, List.count_eq_zero.mpr h]
  simp_rw [degree_eq, count]
  rw [count_edges]
  have h := walk_ends p.steps p.walksTo v
  simp only [tick, if_neg (Ne.symm (ordinary p.src)), if_neg (Ne.symm (ordinary p.dst)), Nat.add_zero] at h
  exact ⟨_,by rw [h,two_mul]⟩

theorem counts_euler (ps : Counts G) : InnerEuler G (loadUnits ps) := by
  intro v ordinary
  induction ps with
  | nil => simp [loadUnits,degree]
  | cons p ps ih =>
    have head := (route_even p.1 v ordinary).mul_left p.2
    rw [degree_eq] at head ih ⊢
    have hc (e : Fin G.nE) :
        loadUnits (p::ps) e = p.2 * (if p.1.uses e then 1 else 0) + loadUnits ps e := by
      simp only [loadUnits, List.map_cons, List.sum_cons]
      split <;> simp
    simp_rw [hc,Nat.mul_add,show ∀ e : Fin G.nE,
      ends v e * (p.2 * (if p.1.uses e then 1 else 0)) =
      p.2 * (ends v e * (if p.1.uses e then 1 else 0)) from fun _ => Nat.mul_left_comm ..]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact head.add ih

theorem available_euler {c : Fin G.nE → ℕ} {d : ℕ} (hd : 0 < d) {ps : Counts G}
    (fits : Feasible G c (interpret d ps)) (euler : InnerEuler G c) :
    InnerEuler G (available c d ps) := by
  intro v hv
  obtain ⟨a, ha⟩ := euler v hv
  obtain ⟨b, hb⟩ := counts_euler (whole d ps) v hv
  have sum : degree G (available c d ps) v + degree G (loadUnits (whole d ps)) v = degree G c v := by
    simp only [degree_eq, ← Finset.sum_add_distrib, ← Nat.mul_add]
    simp only [available,Nat.sub_add_cancel (whole_fits hd fits _)]
  exact ⟨a-b, by omega⟩

theorem core_eq (d : ℕ) (hd : 0 < d) (ps : Counts G) (p : Fin G.nE → Fin 2) :
    core d ps p = roundedCapacity (interpret d (tails d ps)) p := by
  funext e
  suffices h : (loadUnits (tails d ps) e) ⌈/⌉ d = ⌈load (interpret d (tails d ps)) e⌉₊ by
    simp only [core, roundedCapacity,h]
  have equiv (x : ℕ) : (loadUnits (tails d ps) e) ⌈/⌉ d ≤ x ↔ ⌈load (interpret d (tails d ps)) e⌉₊ ≤ x := by
    rw [ceilDiv_le_iff_le_mul hd, Nat.ceil_le, load_interpret, div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d), mul_comm (x:ℝ)]
    norm_cast
  exact le_antisymm ((equiv _).mpr le_rfl) ((equiv _).mp le_rfl)

private theorem small_tails (d : ℕ) (hd : 0 < d) (ps : Counts G) :
    ∀ a ∈ interpret d (tails d ps), a.2 ≤ 1 := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
  change ((q.2 % d : ℕ) : ℝ)/d ≤ 1
  rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d), one_mul]
  exact_mod_cast (Nat.mod_lt q.2 hd).le

/-- A bounded Euler instance on the original edge IDs, with the same fractional
tail optimum. Its edge and degree bounds depend solely on the number of edges. -/
theorem core_spec {c : Fin G.nE → ℕ} {d : ℕ} (hd : 0 < d) {ps : Counts G}
    (opt : Optimal G c (interpret d ps)) (euler : InnerEuler G c) (sparse : ps.length ≤ G.nE)
    (p : Fin G.nE → Fin 2) (parity : HasCapacityParity (available c d ps) p) :
    Optimal G (core d ps p) (interpret d (tails d ps)) ∧ InnerEuler G (core d ps p) ∧
    (∀ e, core d ps p e ≤ G.nE+1) ∧ (∀ v, degree G (core d ps p) v ≤ 4*G.nE) := by
  rw [core_eq d hd]
  have card : (interpret d (tails d ps)).length ≤ G.nE := by simpa [interpret,tails] using sparse
  exact ⟨rounded_optimal (tail_optimal hd opt) parity,
    rounded_innerEuler _ (available_euler hd opt.1 euler) parity,
    rounded_edge_le _ (small_tails d hd ps) card p, rounded_degree_le _ (small_tails d hd ps) card p⟩

/-- Reinsert the reserved paths at the requested grid scale. -/
def restore (d k : ℕ) (ps answer : Counts G) : Counts G := multiply k (whole d ps) ++ answer

theorem restore_correct {c : Fin G.nE → ℕ} {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {ps answer : Counts G} (opt : Optimal G c (interpret d ps)) (p : Fin G.nE → Fin 2)
    (parity : HasCapacityParity (available c d ps) p)
    (solved : Optimal G (core d ps p) (interpret k answer)) :
    Optimal G c (interpret k (restore d k ps answer)) ∧ OnGrid k (interpret k (restore d k ps answer)) := by
  let g : Generator G := ⟨1, whole d ps, core d ps p, interpret d (tails d ps), answer⟩
  have tail := tail_optimal hd opt
  have bounded := rounded_optimal tail parity
  rw [←core_eq d hd] at bounded
  have budget (e : Fin G.nE) : core d ps p e ≤ available c d ps e := by
    rw [core_eq d hd]
    exact (roundedCapacity_spec _ p e).2 _ (tail.1.2 e) (parity e)
  have assembled := assemble_correct k hk [g] c (interpret d ps) opt
    (fun e => by
      simp only [g,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,Nat.cast_one,add_zero]
      exact (add_le_add_left (by exact_mod_cast budget e : (core d ps p e : ℝ) ≤ _) _).trans_eq
        (total_capacity hd opt.1 e))
    (by simpa [g] using split_value d hd ps) (by simpa [g] using bounded.1) (by simpa [g] using solved)
  simpa [assemble, g, restore, multiply, List.map_id_fun] using assembled

end Multiflow.DoubleClique.ReserveCore
