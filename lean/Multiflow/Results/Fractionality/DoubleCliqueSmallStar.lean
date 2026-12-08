import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Mathlib.Tactic.NormNum

/-! A physical unit star forces every guaranteed grid for the (1,3) metric
to have even denominator. The isolated left terminal is vertex 3; the
center is vertex 4. Every positive path joins two of the three right leaves. -/

namespace Multiflow.DoubleClique.SmallStar

abbrev T := Terminal 1 3
abbrev E := Fin 3
abbrev V := Fin 5

private def leaf (i : Fin 3) : V := ⟨i.val, by omega⟩
private def site : T → V
  | .inl _ => 3
  | .inr i => leaf i

abbrev network : Network 1 3 where
  nV := 5
  nE := 3
  edge e := (leaf e,4)
  terminal := site
  terminal_injective := by
    intro s t
    exact (by decide : ∀ s t : T, site s = site t → s = t) s t

private def path (i j : E) (hne : i ≠ j) : Route network where
  src := .inr i
  dst := .inr j
  distinct := fun h => hne (Sum.inr.inj h)
  steps := [(i,4),(j,leaf j)]
  walksTo := ⟨Or.inl rfl, Or.inr rfl, rfl⟩
  simple := (by decide : ∀ i j : E, i ≠ j → [leaf i, (4 : V), leaf j].Nodup) i j hne
  interior := by
    intro v hv t
    have h : v = 4 := by simpa using hv
    exact h ▸ ((by decide : ∀ t : T, (4 : V) ≠ site t) t)

private noncomputable def candidate : Stock network :=
  [(path 0 1 (by decide),1/2), (path 0 2 (by decide),1/2), (path 1 2 (by decide),1/2)]

private theorem candidate_feasible : Feasible network (fun _ => 1) candidate := by
  constructor
  · intro a ha
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl <;> norm_num
  · intro e
    have h01 : ∀ e : E, (path 0 1 (by decide)).uses e =
        decide (e.val = 0 ∨ e.val = 1) := by decide
    have h02 : ∀ e : E, (path 0 2 (by decide)).uses e =
        decide (e.val = 0 ∨ e.val = 2) := by decide
    have h12 : ∀ e : E, (path 1 2 (by decide)).uses e =
        decide (e.val = 1 ∨ e.val = 2) := by decide
    have he : e = 0 ∨ e = 1 ∨ e = 2 :=
      (by decide : ∀ e : E, e = 0 ∨ e = 1 ∨ e = 2) e
    rcases he with rfl|rfl|rfl <;> norm_num [load, candidate, h01, h02, h12]

private theorem candidate_value : value candidate = 3 := by
  norm_num [candidate, value, path, dist, Fin.ext_iff]

private theorem walk_isolated (u v : V) (xs : List (E × V)) (h : network.WalksTo u xs v) :
    (u = 3 ↔ v = 3) := by
  induction xs generalizing u with
  | nil => change u = v at h; rw [h]
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    obtain ⟨hj,ht⟩ := h
    have he := (by decide : ∀ (e : E) (u w : V),
      (leaf e, (4 : V)) = (u,w) ∨ (leaf e, (4 : V)) = (w,u) → (u = 3 ↔ w = 3)) e u w hj
    exact he.trans (ih w ht)

private theorem reward_two (r : Route network) : dist r.src r.dst = 2 := by
  have h := walk_isolated _ _ _ r.walksTo
  exact (by decide : ∀ s t : T, s ≠ t → (site s = 3 ↔ site t = 3) → dist s t = 2)
    r.src r.dst r.distinct h

private theorem crosses (e : E) (u v : V) (xs : List (E × V)) (h : network.WalksTo u xs v)
    (hd : ¬(u = leaf e ↔ v = leaf e)) : e ∈ xs.map Prod.fst := by
  induction xs generalizing u with
  | nil => change u = v at h; subst v; exact (hd Iff.rfl).elim
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    rcases h with ⟨hj,ht⟩
    by_cases hw : u = leaf e ↔ w = leaf e
    · exact List.mem_cons.mpr (Or.inr (ih w ht (fun h => hd (hw.trans h))))
    · have cert := (by decide : ∀ (e f : E) (u w : V),
        (leaf f, (4 : V)) = (u,w) ∨ (leaf f, (4 : V)) = (w,u) →
        ¬(u = leaf e ↔ w = leaf e) → e = f) e f u w hj hw
      exact List.mem_cons.mpr (Or.inl cert)

private theorem each_path (r : Route network) :
    2 ≤ ((r.uses 0).toNat + (r.uses 1).toNat + (r.uses 2).toNat) := by
  have h (e : E) (hd : ¬(site r.src = leaf e ↔ site r.dst = leaf e)) : r.uses e = true :=
    List.contains_iff_mem.mpr (crosses _ _ _ _ r.walksTo hd)
  have cert : ∀ (s t : T) (x y z : Bool), s ≠ t → (site s = 3 ↔ site t = 3) →
      (¬(site s = leaf 0 ↔ site t = leaf 0) → x = true) →
      (¬(site s = leaf 1 ↔ site t = leaf 1) → y = true) →
      (¬(site s = leaf 2 ↔ site t = leaf 2) → z = true) →
      2 ≤ x.toNat + y.toNat + z.toNat := by decide
  exact cert _ _ _ _ _ r.distinct (walk_isolated _ _ _ r.walksTo) (h 0) (h 1) (h 2)

private theorem value_le_loads (F : Stock network) (hn : ∀ a ∈ F, 0 ≤ a.2) :
    value F ≤ load F 0 + load F 1 + load F 2 := by
  induction F with
  | nil => simp [value,load]
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    have hw := hn (r,w) (by simp)
    change 0 ≤ w at hw
    have hh := ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))
    have hp := each_path r
    change (dist r.src r.dst : ℝ)*w + value F ≤
      ((if r.uses 0 then w else 0) + load F 0) +
      ((if r.uses 1 then w else 0) + load F 1) +
      ((if r.uses 2 then w else 0) + load F 2)
    rw [reward_two]
    cases h0 : r.uses 0 <;> cases h1 : r.uses 1 <;> cases h2 : r.uses 2 <;>
      norm_num [h0,h1,h2,Bool.toNat] at hp ⊢ <;> linarith

theorem candidate_optimal : Optimal network (fun _ => 1) candidate := by
  refine ⟨candidate_feasible, fun F hf => ?_⟩
  rw [candidate_value]
  have h := value_le_loads F hf.1
  have h0 := hf.2 0
  have h1 := hf.2 1
  have h2 := hf.2 2
  norm_num at h0 h1 h2
  linarith

private theorem even_value {k : ℕ} (F : Stock network) (hg : OnGrid k F) :
    ∃ s : ℕ, (k : ℝ) * value F = 2 * s := by
  induction F with
  | nil => exact ⟨0, by simp [value]⟩
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    obtain ⟨z,hz⟩ := hg (r,w) (by simp)
    obtain ⟨s,hs⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    change (k:ℝ) * w = z at hz
    refine ⟨z+s, ?_⟩
    change (k:ℝ) * ((dist r.src r.dst : ℝ)*w + value F) = _
    rw [reward_two, mul_add, hs]
    push_cast
    linarith [show (k:ℝ)*(2*w) = 2*(k*w) by ring]

theorem general_lower {k : ℕ} (h : GeneralBound 1 3 k) : 2 ∣ k := by
  obtain ⟨F,ho,hg⟩ := h network (fun _ => 1)
  obtain ⟨z,hz⟩ := even_value F hg
  have he := le_antisymm (candidate_optimal.2 F ho.1) (ho.2 candidate candidate_feasible)
  rw [he, candidate_value] at hz
  have hi : k * 3 = 2 * z := by exact_mod_cast hz
  omega

end Multiflow.DoubleClique.SmallStar
