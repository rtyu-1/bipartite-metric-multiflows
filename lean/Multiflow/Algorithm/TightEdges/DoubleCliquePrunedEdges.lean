import Multiflow.Existence.Reductions.DoubleCliqueUnitExpansion

/-! Deleting zero-capacity physical edges preserves feasible objective values.
Every positive-weight path in a feasible stock survives the deletion. -/
namespace Multiflow.DoubleClique
namespace PrunedEdges

open UnitExpansion (mapSteps)

variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

abbrev Active := {e : Fin G.nE // 0 < c e}

noncomputable def net : Network n m where
  nV := G.nV
  nE := Fintype.card (Active G c)
  edge j := G.edge (((Fintype.equivFin (Active G c)).symm j).val)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

noncomputable def original (j : Fin (net G c).nE) : Fin G.nE :=
  ((Fintype.equivFin (Active G c)).symm j).val

noncomputable def code (e : Fin G.nE) (pos : 0 < c e) : Fin (net G c).nE :=
  Fintype.equivFin (Active G c) ⟨e,pos⟩

@[simp] theorem original_code (e) (h) : original G c (code G c e h) = e := by
  simp [original,code]

theorem original_injective : Function.Injective (original G c) := fun _ _ h =>
  (Fintype.equivFin (Active G c)).symm.injective (Subtype.ext h)

theorem original_pos (j) : 0 < c (original G c j) :=
  ((Fintype.equivFin (Active G c)).symm j).property

noncomputable def cap (j : Fin (net G c).nE) : ℕ := c (original G c j)

theorem degree_eq (v : Fin G.nV) : degree (net G c) (cap G c) v = degree G c v := by
  classical
  let cost (e : Fin G.nE) := (if (G.edge e).1 = v then c e else 0) +
    (if (G.edge e).2 = v then c e else 0)
  change (∑ j : Fin (net G c).nE, cost (original G c j)) = ∑ e, cost e
  apply (((Fintype.equivFin (Active G c)).sum_comp (fun j => cost (original G c j))).symm).trans
  simp only [original,Equiv.symm_apply_apply]
  have dead (a : {e : Fin G.nE // ¬ 0 < c e}) : cost a.val = 0 := by
    have hz : c a.val = 0 := Nat.eq_zero_of_not_pos a.property
    simp [cost,hz]
  simpa only [dead,Finset.sum_const_zero,add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun e => 0 < c e) cost

private theorem project_walk (xs : List (Fin (net G c).nE × Fin G.nV)) {u v}
    (h : (net G c).WalksTo u xs v) : G.WalksTo u (mapSteps (original G c) xs) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

noncomputable def project (q : Route (net G c)) : Route G where
  src := q.src
  dst := q.dst
  distinct := q.distinct
  steps := mapSteps (original G c) q.steps
  walksTo := project_walk G c _ q.walksTo
  simple := by simpa using q.simple
  interior := by simpa using q.interior

private theorem lift_walk (xs : List (Fin G.nE × Fin G.nV)) {u v}
    (hw : G.WalksTo u xs v) (active : ∀ e ∈ xs.map Prod.fst, 0 < c e) :
    ∃ ys : List (Fin (net G c).nE × Fin G.nV),
      (net G c).WalksTo u ys v ∧ mapSteps (original G c) ys = xs := by
  induction xs generalizing u with
  | nil => exact ⟨[],hw,rfl⟩
  | cons z xs ih =>
    obtain ⟨ys,ht,hy⟩ := ih hw.2 (fun e he => active e (List.mem_cons_of_mem _ he))
    let j := code G c z.1 (active _ List.mem_cons_self)
    refine ⟨(j,z.2)::ys,⟨?_,ht⟩,?_⟩
    · simpa [j,Network.Joins,net,code] using hw.1
    · change (original G c j,z.2) :: mapSteps (original G c) ys = z :: xs
      simp [j,hy]

theorem route_survives (p : Route G) (active : ∀ e, p.uses e = true → 0 < c e) :
    ∃ q : Route (net G c), project G c q = p := by
  rcases p with ⟨s,t,ne,xs,hw,hs,hi⟩
  obtain ⟨ys,walk,hm⟩ := lift_walk G c xs hw (fun e he => active e (List.contains_iff_mem.mpr he))
  subst xs
  let q : Route (net G c) := ⟨s,t,ne,ys,walk,by simpa using hs,by simpa using hi⟩
  exact ⟨q,rfl⟩

private theorem uses_original (q : Route (net G c)) (j) :
    (project G c q).uses (original G c j) = q.uses j := by
  apply Bool.eq_iff_iff.mpr
  simp only [Route.uses,project,UnitExpansion.mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    rwa [(original_injective G c h)] at ha
  · intro h
    exact ⟨j,h,rfl⟩

private theorem unused_at_zero (q : Route (net G c)) {e} (dead : c e = 0) :
    (project G c q).uses e = false := by
  cases hu : (project G c q).uses e with
  | false => rfl
  | true =>
    simp only [Route.uses,project,UnitExpansion.mapSteps_edges,List.contains_iff_mem,List.mem_map] at hu
    obtain ⟨j,_,rfl⟩ := hu
    have := original_pos G c j
    omega

noncomputable def projectStock (F : Stock (net G c)) : Stock G :=
  F.map (fun z => (project G c z.1,z.2))

theorem project_load (F : Stock (net G c)) (j) :
    load (projectStock G c F) (original G c j) = load F j := by
  simp [load,projectStock,List.map_map,Function.comp_def,uses_original]

theorem project_value (F : Stock (net G c)) : value (projectStock G c F) = value F := by
  simp [value,projectStock,project,List.map_map,Function.comp_def]

theorem project_feasible (F : Stock (net G c)) (feas : Feasible _ (cap G c) F) :
    Feasible G c (projectStock G c F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact feas.1 a ha
  · intro e
    by_cases pos : 0 < c e
    · simpa only [← project_load G c,cap,original_code] using feas.2 (code G c e pos)
    · have dead := Nat.eq_zero_of_not_pos pos
      simp [load,projectStock,List.map_map,Function.comp_def,unused_at_zero G c _ dead,dead]

private theorem active_of_weight (F : Stock G) (feas : Feasible G c F)
    (z : Route G × ℝ) (hz : z ∈ F) (hw : 0 < z.2) (e) (hu : z.1.uses e = true) :
    0 < c e := by
  let mass (a : Route G × ℝ) := if a.1.uses e then a.2 else 0
  have nn (x) (hx : x ∈ F.map mass) : 0 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    unfold mass
    split
    · exact feas.1 a ha
    · exact le_rfl
  have bound := List.single_le_sum nn (mass z) (List.mem_map_of_mem hz)
  change (if z.1.uses e then z.2 else 0) ≤ load F e at bound
  rw [if_pos hu] at bound
  exact_mod_cast hw.trans_le (bound.trans (feas.2 e))

private theorem lift_supported (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (active : ∀ z ∈ F, 0 < z.2 → ∀ e, z.1.uses e = true → 0 < c e) :
    ∃ U : Stock (net G c), (∀ z ∈ U, 0 ≤ z.2) ∧ value U = value F ∧
      ∀ j, load U j = load F (original G c j) := by
  induction F with
  | nil => exact ⟨[],by simp,rfl,fun _ => rfl⟩
  | cons z F ih =>
    obtain ⟨U,un,uv,ul⟩ := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
      (fun a ha => active a (List.mem_cons_of_mem _ ha))
    have nonneg := nn z List.mem_cons_self
    by_cases hw : z.2 = 0
    · refine ⟨U,un,?_,?_⟩
      · simpa [value,hw] using uv
      · intro j
        simpa [load,hw] using ul j
    · obtain ⟨q,hq⟩ := route_survives G c z.1
        (active z List.mem_cons_self (lt_of_le_of_ne nonneg (Ne.symm hw)))
      refine ⟨(q,z.2)::U,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact nonneg
        · exact un a h
      · change (dist q.src q.dst : ℝ) * z.2 + value U = (dist z.1.src z.1.dst : ℝ) * z.2 + value F
        rw [← hq,uv]
        rfl
      · intro j
        change (if q.uses j then z.2 else 0) + load U j =
          (if z.1.uses (original G c j) then z.2 else 0) + load F (original G c j)
        rw [← hq,uses_original,ul]

theorem lift_feasible (F : Stock G) (feas : Feasible G c F) :
    ∃ U : Stock (net G c), Feasible (net G c) (cap G c) U ∧ value U = value F := by
  obtain ⟨U,nn,val,loads⟩ := lift_supported G c F feas.1 (active_of_weight G c F feas)
  exact ⟨U,⟨nn,fun j => (loads j).le.trans (feas.2 _)⟩,val⟩

theorem gridOpt_project {k : ℕ} (h : GridOpt (net G c) (cap G c) k) : GridOpt G c k := by
  obtain ⟨F,opt,grid⟩ := h
  refine ⟨projectStock G c F,⟨project_feasible G c F opt.1,?_⟩,?_⟩
  · intro H feas
    obtain ⟨U,uf,uv⟩ := lift_feasible G c H feas
    rw [project_value,← uv]
    exact opt.2 U uf
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact grid a ha

end PrunedEdges

/-- For every denominator the universal inner Eulerian theorem reduces to
networks whose every physical edge has capacity exactly one. -/
theorem UnitExpansion.eulerBound_of_all_one {n m k : ℕ}
    (unit : ∀ H : Network n m, InnerEuler H (fun _ => 1) → GridOpt H (fun _ => 1) k) :
    EulerBound n m k := by
  apply UnitExpansion.eulerBound_of_unit
  intro G c small even
  have one : PrunedEdges.cap G c = fun _ => 1 := funext fun j =>
    Nat.le_antisymm (small _) (PrunedEdges.original_pos G c j)
  apply PrunedEdges.gridOpt_project G c
  rw [one]
  apply unit
  rw [← one]
  intro v ord
  rw [PrunedEdges.degree_eq]
  exact even v ord

end Multiflow.DoubleClique
