import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-! The terminal-saturated, free-pairing problem for *all* part sizes.
Attaining the terminal capacity ceiling forces every terminal to be full
and every positive path to have both endpoints in the same part. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

private def incidence (G : Network n m) (v : Fin G.nV) (e : Fin G.nE) : ℕ :=
  (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0)

private def flags (p : Route G) (t : Terminal n m) : ℕ :=
  (if p.src = t then 1 else 0) + (if p.dst = t then 1 else 0)

noncomputable def terminalLoad (F : Stock G) (t : Terminal n m) : ℝ :=
  (F.map fun a => (flags a.1 t : ℝ) * a.2).sum

noncomputable def terminalCeiling (G : Network n m) (c : Fin G.nE → ℕ) : ℝ :=
  ∑ t, (degree G c (G.terminal t) : ℝ)

def SaturatedPairing (G : Network n m) (c : Fin G.nE → ℕ) (F : Stock G) : Prop :=
  (∀ t, terminalLoad F t = (degree G c (G.terminal t) : ℝ)) ∧
  ∀ a ∈ F, 0 < a.2 → dist a.1.src a.1.dst = 2

private theorem end_edge (xs : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV}
    (walk : G.WalksTo u xs v) (ne : u ≠ v) :
    ∃ e ∈ xs.map Prod.fst, 0 < incidence G v e := by
  induction xs generalizing u with
  | nil => exact (ne walk).elim
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    by_cases eq : w = v
    · subst w
      refine ⟨e,List.mem_cons_self,?_⟩
      rcases walk.1 with h | h <;> simp [incidence,h]
    · obtain ⟨f,hf,hpos⟩ := ih walk.2 eq
      exact ⟨f,List.mem_cons_of_mem _ hf,hpos⟩

private theorem start_edge (xs : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV}
    (walk : G.WalksTo u xs v) (ne : u ≠ v) :
    ∃ e ∈ xs.map Prod.fst, 0 < incidence G u e := by
  cases xs with
  | nil => exact (ne walk).elim
  | cons x xs =>
    refine ⟨x.1,List.mem_cons_self,?_⟩
    rcases walk.1 with h | h <;> simp [incidence,h]

private theorem flags_pay (p : Route G) (t : Terminal n m) :
    flags p t ≤ ∑ e, if p.uses e then incidence G (G.terminal t) e else 0 := by
  have ne := G.terminal_injective.ne p.distinct
  have pay (e : Fin G.nE) (he : e ∈ p.steps.map Prod.fst)
      (hp : 0 < incidence G (G.terminal t) e) :
      1 ≤ ∑ f, if p.uses f then incidence G (G.terminal t) f else 0 := by
    have one := Finset.single_le_sum (s := Finset.univ)
      (f := fun f => if p.uses f then incidence G (G.terminal t) f else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have used : p.uses e = true := List.contains_iff_mem.mpr he
    simp only [used,if_true] at one
    exact hp.trans_le one
  by_cases hs : p.src = t
  · obtain ⟨e,he,hp⟩ := start_edge p.steps p.walksTo ne
    have hd : p.dst ≠ t := hs ▸ p.distinct.symm
    simpa [flags,hs,hd] using pay e he (hs ▸ hp)
  by_cases hd : p.dst = t
  · obtain ⟨e,he,hp⟩ := end_edge p.steps p.walksTo ne
    simpa [flags,hs,hd] using pay e he (hd ▸ hp)
  simp [flags,hs,hd]

private theorem terminalLoad_account (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2)
    (t : Terminal n m) : terminalLoad F t ≤ ∑ e, (incidence G (G.terminal t) e : ℝ) * load F e := by
  let hits (e : Fin G.nE) : ℝ := incidence G (G.terminal t) e
  change terminalLoad F t ≤ ∑ e, hits e * load F e
  induction F with
  | nil => simp [terminalLoad,load]
  | cons a rest ih =>
    have bound : (flags a.1 t : ℝ) ≤ ∑ e, if a.1.uses e then hits e else 0 := by
      dsimp only [hits]
      exact_mod_cast flags_pay a.1 t
    have one := mul_le_mul_of_nonneg_right bound (nn a List.mem_cons_self)
    rw [Finset.sum_mul] at one
    have tail := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
    have eq (e : Fin G.nE) : hits e * load (a::rest) e =
        (if a.1.uses e then hits e else 0) * a.2 + hits e * load rest e := by
      by_cases h : a.1.uses e = true <;> simp [load,h,mul_add]
    simp_rw [eq]
    rw [Finset.sum_add_distrib]
    exact add_le_add one tail

private theorem incidence_cost (c : Fin G.nE → ℕ) (t : Terminal n m) :
    (∑ e, (incidence G (G.terminal t) e : ℝ) * c e) = (degree G c (G.terminal t) : ℝ) := by
  unfold degree
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  simp [incidence,add_mul,ite_mul]

theorem terminalLoad_le {F : Stock G} {c : Fin G.nE → ℕ} (valid : Feasible G c F)
    (t : Terminal n m) : terminalLoad F t ≤ (degree G c (G.terminal t) : ℝ) := by
  rw [← incidence_cost]
  exact (terminalLoad_account F valid.1 t).trans (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (valid.2 e) (Nat.cast_nonneg _))

/-- Saturating a pooled terminal fills each individual incident physical
edge, including every arm among several parallel edges. -/
theorem incident_full_of_terminalLoad {F : Stock G} {c : Fin G.nE → ℕ} (valid : Feasible G c F)
    (t : Terminal n m) (full : terminalLoad F t = (degree G c (G.terminal t) : ℝ))
    (e : Fin G.nE) (edge : (G.edge e).1 = G.terminal t ∨ (G.edge e).2 = G.terminal t) :
    load F e = (c e : ℝ) := by
  have one f := mul_le_mul_of_nonneg_left (valid.2 f)
    (Nat.cast_nonneg (incidence G (G.terminal t) f) : (0 : ℝ) ≤ _)
  have lower := terminalLoad_account F valid.1 t
  rw [full, ← incidence_cost] at lower
  have eq := (Finset.sum_eq_sum_iff_of_le (fun f _ => one f)).mp
    ((Finset.sum_le_sum (fun f _ => one f)).antisymm lower) e (Finset.mem_univ e)
  have pos : 0 < incidence G (G.terminal t) e := by
    rcases edge with h | h <;> simp [incidence,h]
  exact mul_left_cancel₀ (Nat.cast_pos.mpr pos).ne' eq

private theorem flags_sum (p : Route G) : ∑ t, (flags p t : ℝ) = 2 := by
  simp [flags,Finset.sum_add_distrib,eq_comm]
  norm_num

private theorem sum_terminalLoad (F : Stock G) :
    ∑ t, terminalLoad F t = 2 * (F.map Prod.snd).sum := by
  induction F with
  | nil => simp [terminalLoad]
  | cons a rest ih =>
    change (∑ t, ((flags a.1 t : ℝ) * a.2 + terminalLoad rest t)) = _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, flags_sum, ih]
    simp [mul_add]

private theorem distance_bound (s t : Terminal n m) : dist s t ≤ 2 := by
  cases s <;> cases t <;> simp [dist] <;> split <;> decide

private theorem value_le_mass (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    value F ≤ 2 * (F.map Prod.snd).sum := by
  induction F with
  | nil => simp [value]
  | cons a rest ih =>
    have head := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (distance_bound a.1.src a.1.dst) : (dist a.1.src a.1.dst : ℝ) ≤ 2)
      (nn a List.mem_cons_self)
    simpa only [value, List.map_cons, List.sum_cons,mul_add] using
      add_le_add head (ih (fun b hb => nn b (List.mem_cons_of_mem _ hb)))

private theorem equal_mass_iff (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    value F = 2 * (F.map Prod.snd).sum ↔ ∀ a ∈ F, 0 < a.2 → dist a.1.src a.1.dst = 2 := by
  induction F with
  | nil => simp [value]
  | cons a rest ih =>
    have hn := nn a List.mem_cons_self
    have ht : ∀ b ∈ rest, 0 ≤ b.2 := fun b hb => nn b (List.mem_cons_of_mem _ hb)
    have bound := value_le_mass rest ht
    have hd : (dist a.1.src a.1.dst : ℝ) ≤ 2 := by exact_mod_cast distance_bound a.1.src a.1.dst
    have head := mul_le_mul_of_nonneg_right hd hn
    change (dist a.1.src a.1.dst : ℝ) * a.2 + value rest =
        2 * (a.2 + (rest.map Prod.snd).sum) ↔ _
    rw [mul_add, List.forall_mem_cons, ← ih ht]
    constructor
    · intro h
      refine ⟨fun hp => ?_,by linarith⟩
      have he := mul_right_cancel₀ hp.ne' (by linarith :
        (dist a.1.src a.1.dst : ℝ) * a.2 = 2 * a.2)
      exact_mod_cast he
    · rintro ⟨h,tail⟩
      rw [tail]
      rcases hn.eq_or_lt with zero | hp
      · rw [← zero]; ring
      · rw [h hp]; norm_num

theorem value_le_ceiling {F : Stock G} {c : Fin G.nE → ℕ} (valid : Feasible G c F) :
    value F ≤ terminalCeiling G c := by
  calc
    value F ≤ 2 * (F.map Prod.snd).sum := value_le_mass F valid.1
    _ = ∑ t, terminalLoad F t := (sum_terminalLoad F).symm
    _ ≤ _ := Finset.sum_le_sum (fun t _ => terminalLoad_le valid t)

theorem ceiling_iff_saturated {F : Stock G} {c : Fin G.nE → ℕ} (valid : Feasible G c F) :
    value F = terminalCeiling G c ↔ SaturatedPairing G c F := by
  have lower := value_le_mass F valid.1
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun t _ => terminalLoad_le valid t)
  constructor
  · intro eq
    have total : (∑ t, terminalLoad F t) = terminalCeiling G c := by
      exact le_antisymm upper (eq ▸ (sum_terminalLoad F ▸ lower))
    refine ⟨fun t => (Finset.sum_eq_sum_iff_of_le (fun i _ => terminalLoad_le valid i)).mp total
      t (Finset.mem_univ t), (equal_mass_iff F valid.1).mp ?_⟩
    rw [← sum_terminalLoad, total, eq]
  · rintro ⟨full,pairs⟩
    rw [(equal_mass_iff F valid.1).mpr pairs, ← sum_terminalLoad, terminalCeiling]
    exact Finset.sum_congr rfl (fun t _ => full t)

/-- If the saturated free-pairing problem is feasible over the reals, a
grid optimum of the metric problem realizes it on that same grid. -/
theorem saturatedGrid_of_gridOpt {c : Fin G.nE → ℕ} {k : ℕ}
    (realizable : ∃ H, Feasible G c H ∧ SaturatedPairing G c H)
    (opt : GridOpt G c k) : ∃ F, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F := by
  obtain ⟨H,hH,sat⟩ := realizable
  obtain ⟨F,⟨hF,best⟩,grid⟩ := opt
  refine ⟨F,hF,(ceiling_iff_saturated hF).mp (le_antisymm (value_le_ceiling hF) ?_),grid⟩
  rw [← (ceiling_iff_saturated hH).mpr sat]
  exact best H hH

end Multiflow.DoubleClique
