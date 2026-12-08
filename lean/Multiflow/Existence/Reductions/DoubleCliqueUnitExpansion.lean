import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-! Expand an integer-capacity edge into distinguishable parallel unit
edges. A zero-capacity edge keeps one inactive copy, so choosing a copy
of every edge is possible even before discarding zero-weight paths. -/
namespace Multiflow.DoubleClique.UnitExpansion

variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

abbrev Fiber (e : Fin G.nE) := Fin (max 1 (c e))
abbrev Copies := Σ e, Fiber G c e
abbrev Selectors := ∀ e, Fiber G c e

noncomputable def net : Network n m where
  nV := G.nV
  nE := Fintype.card (Copies G c)
  edge j := G.edge (((Fintype.equivFin (Copies G c)).symm j).1)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

noncomputable def index (e : Fin G.nE) (j : Fiber G c e) : Fin (net G c).nE :=
  Fintype.equivFin _ ⟨e,j⟩

noncomputable def parent (j : Fin (net G c).nE) : Fin G.nE :=
  ((Fintype.equivFin (Copies G c)).symm j).1

noncomputable def cap (j : Fin (net G c).nE) : ℕ :=
  if c (parent G c j) = 0 then 0 else 1

@[simp] theorem parent_index (e) (j : Fiber G c e) : parent G c (index G c e j) = e := by
  simp [parent,index]

theorem cap_le_one (j) : cap G c j ≤ 1 := by unfold cap; split <;> decide

theorem degree_eq (v : Fin G.nV) : degree (net G c) (cap G c) v = degree G c v := by
  classical
  unfold degree
  let cost (i : Fin (net G c).nE) := (if ((net G c).edge i).1 = v then cap G c i else 0) +
    (if ((net G c).edge i).2 = v then cap G c i else 0)
  change (∑ i, cost i) = _
  apply (((Fintype.equivFin (Copies G c)).sum_comp cost).symm).trans
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : c e = 0
  · simp [cost,net,cap,parent,h]
  · have hc : 1 ≤ c e := Nat.pos_of_ne_zero h
    by_cases u : (G.edge e).1 = v <;> by_cases w : (G.edge e).2 = v <;>
      simp [cost,net,cap,parent,Fiber,h,max_eq_right hc,u,w,two_mul,Nat.mul_two]

theorem innerEuler (h : InnerEuler G c) : InnerEuler (net G c) (cap G c) := by
  intro v ord
  rw [degree_eq]
  exact h v ord

def mapSteps {A B V : Type*} (f : A → B) (xs : List (A × V)) :=
  xs.map (fun z => (f z.1,z.2))

@[simp] theorem mapSteps_vertices {A B V : Type*} (f : A → B) (xs : List (A × V)) :
    (mapSteps f xs).map Prod.snd = xs.map Prod.snd := by simp [mapSteps,List.map_map,Function.comp_def]

@[simp] theorem mapSteps_edges {A B V : Type*} (f : A → B) (xs : List (A × V)) :
    (mapSteps f xs).map Prod.fst = (xs.map Prod.fst).map f := by simp [mapSteps,List.map_map,Function.comp_def]

private theorem project_walk (xs : List (Fin (net G c).nE × Fin G.nV)) {u v}
    (h : (net G c).WalksTo u xs v) : G.WalksTo u (mapSteps (parent G c) xs) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

private theorem lift_walk (s : Selectors G c) (xs : List (Fin G.nE × Fin G.nV)) {u v}
    (h : G.WalksTo u xs v) :
    (net G c).WalksTo u (mapSteps (fun e => index G c e (s e)) xs) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons x xs ih =>
    refine ⟨?_,ih h.2⟩
    simpa [Network.Joins,net,index] using h.1

noncomputable def project (p : Route (net G c)) : Route G where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := mapSteps (parent G c) p.steps
  walksTo := project_walk _ _ _ p.walksTo
  simple := by simpa using p.simple
  interior := by simpa using p.interior

noncomputable def lift (s : Selectors G c) (p : Route G) : Route (net G c) where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := mapSteps (fun e => index G c e (s e)) p.steps
  walksTo := lift_walk _ _ _ _ p.walksTo
  simple := by simpa using p.simple
  interior := by simpa using p.interior

private theorem project_used (p : Route (net G c)) (e : Fin G.nE) :
    (project G c p).uses e = true ↔ ∃ j : Fiber G c e, p.uses (index G c e j) = true := by
  simp only [Route.uses,project,mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨⟨v,j⟩,rfl⟩ := (Fintype.equivFin (Copies G c)).surjective a
    change parent G c (index G c v j) = e at he
    rw [parent_index] at he
    subst v
    exact ⟨j,ha⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,hj,parent_index G c e j⟩

private theorem lift_used (s : Selectors G c) (p : Route G) (e : Fin G.nE) (j : Fiber G c e) :
    (lift G c s p).uses (index G c e j) = true ↔ p.uses e = true ∧ s e = j := by
  simp only [Route.uses,lift,mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have he := congrArg (parent G c) h
    simp only [parent_index] at he
    subst a
    have eq := (Fintype.equivFin (Copies G c)).injective h
    exact ⟨ha,(Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq⟩
  · rintro ⟨ha,h⟩
    exact ⟨e,ha,congrArg _ h⟩

private theorem fiber_pos (e : Fin G.nE) : 0 < Fintype.card (Fiber G c e) := by
  simp [Fiber]

private noncomputable instance selector_nonempty : Nonempty (Selectors G c) :=
  ⟨fun _ => ⟨0,lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩⟩

private theorem uniform (e : Fin G.nE) (j : Fiber G c e) (w : ℝ) :
    (∑ s : Selectors G c, if s e = j then w / Fintype.card (Selectors G c) else 0) =
      w / Fintype.card (Fiber G c e) := by
  classical
  let R := ∀ a : {a : Fin G.nE // a ≠ e}, Fiber G c a
  let D : Selectors G c ≃ Fiber G c e × R := Equiv.piSplitAt e (Fiber G c)
  have hc : Fintype.card (Selectors G c) = Fintype.card (Fiber G c e) * Fintype.card R :=
    (Fintype.card_congr D).trans (Fintype.card_prod _ _)
  have ht : 0 < Fintype.card (Selectors G c) := Fintype.card_pos
  have hr : Fintype.card R ≠ 0 := by intro h; simp [hc,h] at ht
  have he : Fintype.card (Fiber G c e) ≠ 0 := (fiber_pos G c e).ne'
  change (∑ s : Selectors G c, (fun z : Fiber G c e × R =>
    if z.1 = j then w / Fintype.card (Selectors G c) else 0) (D s)) = _
  rw [D.sum_comp (fun z => if z.1 = j then w / Fintype.card (Selectors G c) else 0),
      Fintype.sum_prod_type]
  simp [hc,Finset.sum_ite_eq', nsmul_eq_mul, mul_ite,hr,he]
  have hr' : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast hr
  have hm : max 1 (c e : ℝ) ≠ 0 := by positivity
  field_simp [hr',hm]
  ring

private noncomputable def packet (p : Route G) (w : ℝ) : Stock (net G c) :=
  (Finset.univ : Finset (Selectors G c)).toList.map
    (fun s => (lift G c s p,w / Fintype.card (Selectors G c)))

private theorem packet_load (p : Route G) (w : ℝ) (e) (j : Fiber G c e) :
    load (packet G c p w) (index G c e j) =
      (if p.uses e then w else 0) / (Fintype.card (Fiber G c e) : ℝ) := by
  classical
  simp only [load,packet,List.map_map,Function.comp_def,Finset.sum_map_toList,lift_used]
  by_cases h : p.uses e = true
  · simpa only [h,true_and,if_true] using uniform G c e j w
  · simp [h]

private theorem packet_value (p : Route G) (w : ℝ) :
    value (packet G c p w) = (dist p.src p.dst : ℝ) * w := by
  classical
  have hn : (Fintype.card (Selectors G c) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [value,packet,List.map_map,Function.comp_def,Finset.sum_map_toList,lift,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  generalize hs : (Fintype.card (Selectors G c) : ℝ) = q at hn ⊢
  field_simp [hn]

/-- Average over one choice of a copy per original edge. The resulting
stock splits every old load equally between that edge's copies. -/
noncomputable def liftStock (F : Stock G) : Stock (net G c) :=
  F.flatMap (fun z => packet G c z.1 z.2)

theorem lift_load (F : Stock G) (e) (j : Fiber G c e) :
    load (liftStock G c F) (index G c e j) = load F e / (Fintype.card (Fiber G c e) : ℝ) := by
  induction F with
  | nil => simp [liftStock,load]
  | cons z F ih =>
    change load (packet G c z.1 z.2 ++ liftStock G c F) _ = _
    have app (P Q : Stock (net G c)) (i) : load (P ++ Q) i = load P i + load Q i := by
      simp [load]
    rw [app,packet_load,ih]
    change _ = ((if z.1.uses e then z.2 else 0) + load F e) / _
    rw [add_div]

theorem lift_value (F : Stock G) : value (liftStock G c F) = value F := by
  induction F with
  | nil => rfl
  | cons z F ih =>
    have app (P Q : Stock (net G c)) : value (P ++ Q) = value P + value Q := by simp [value]
    change value (packet G c z.1 z.2 ++ liftStock G c F) = _
    rw [app,packet_value,ih]
    rfl

theorem lift_feasible (F : Stock G) (feas : Feasible G c F) :
    Feasible (net G c) (cap G c) (liftStock G c F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact div_nonneg (feas.1 a ha) (Nat.cast_nonneg _)
  · intro j
    obtain ⟨⟨e,i⟩,rfl⟩ := (Fintype.equivFin (Copies G c)).surjective j
    change load (liftStock G c F) (index G c e i) ≤ _
    rw [lift_load]
    by_cases h : c e = 0
    · simpa [cap,Fiber,h,parent,Equiv.symm_apply_apply] using feas.2 e
    · have pos : 0 < c e := Nat.pos_of_ne_zero h
      have one : 1 ≤ c e := pos
      have le := (div_le_one (Nat.cast_pos.mpr pos : (0:ℝ) < c e)).mpr (feas.2 e)
      simpa [cap,Fiber,h,max_eq_right one,parent] using le

/-- Projecting preserves the list of stock weights and both endpoints. -/
noncomputable def projectStock (F : Stock (net G c)) : Stock G :=
  F.map (fun z => (project G c z.1,z.2))

theorem project_value (F : Stock (net G c)) : value (projectStock G c F) = value F := by
  simp [value,projectStock,project,List.map_map,Function.comp_def]

private theorem project_load_le (F : Stock (net G c)) (nn : ∀ z ∈ F, 0 ≤ z.2) (e) :
    load (projectStock G c F) e ≤ ∑ j : Fiber G c e, load F (index G c e j) := by
  classical
  induction F with
  | nil => simp [projectStock,load]
  | cons z F ih =>
    have hw := nn z List.mem_cons_self
    have tail := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    let w (j : Fiber G c e) : ℝ := if z.1.uses (index G c e j) then z.2 else 0
    have wpos (j : Fiber G c e) : 0 ≤ w j := by
      by_cases h : z.1.uses (index G c e j) = true <;> simp [w,h,hw]
    have head : (if (project G c z.1).uses e then z.2 else 0) ≤ ∑ j, w j := by
      by_cases h : (project G c z.1).uses e = true
      · obtain ⟨j,hj⟩ := (project_used G c z.1 e).mp h
        simpa [h,w,hj] using Finset.single_le_sum (s := Finset.univ)
          (f := w) (fun i _ => wpos i) (Finset.mem_univ j)
      · simpa [h] using Finset.sum_nonneg (s := Finset.univ) (fun i _ => wpos i)
    change (if (project G c z.1).uses e then z.2 else 0) + load (projectStock G c F) e ≤
      ∑ j, (w j + load F (index G c e j))
    rw [Finset.sum_add_distrib]
    exact add_le_add head tail

theorem project_feasible (F : Stock (net G c)) (feas : Feasible _ (cap G c) F) :
    Feasible G c (projectStock G c F) := by
  refine ⟨?_,fun e => (project_load_le G c F feas.1 e).trans ?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact feas.1 a ha
  · apply (Finset.sum_le_sum (fun j _ => feas.2 (index G c e j))).trans
    by_cases h : c e = 0
    · simp [cap,h]
    · have one : 1 ≤ c e := Nat.pos_of_ne_zero h
      simp [cap,h,Fiber,max_eq_right one]

theorem project_grid {k : ℕ} (F : Stock (net G c)) (grid : OnGrid k F) :
    OnGrid k (projectStock G c F) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact grid a ha

theorem gridOpt_project {k : ℕ} (h : GridOpt (net G c) (cap G c) k) : GridOpt G c k := by
  obtain ⟨F,opt,grid⟩ := h
  refine ⟨projectStock G c F, ⟨project_feasible G c F opt.1,?_⟩,project_grid G c F grid⟩
  intro H valid
  rw [project_value,← lift_value G c H]
  exact opt.2 _ (lift_feasible G c H valid)

/-- Consequently an obstruction remains an obstruction on an actual
unit-capacity multigraph with the same physical vertex degrees. -/
theorem eulerBound_of_unit {k : ℕ}
    (unit : ∀ (H : Network n m) (d : Fin H.nE → ℕ), (∀ e, d e ≤ 1) →
      InnerEuler H d → GridOpt H d k) : EulerBound n m k := by
  intro H d even
  exact gridOpt_project H d (unit _ _ (cap_le_one H d) (innerEuler H d even))

end Multiflow.DoubleClique.UnitExpansion
