import Multiflow.Results.Unweighted.DoubleCliqueUnweightedWiring
import Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion

/-! Reduction to unit supply for same-colour packing, with terminals allowed
inside a path. Arbitrary competing real packings split evenly among parallel
copies. Projection keeps every path weight, and hence its grid. -/
namespace Multiflow.DoubleClique.SameColourPacking
variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

namespace Parallel
open UnitExpansion (net cap mapSteps mapSteps_edges Fiber Selectors Copies index parent parent_index)
open private project_walk lift_walk uniform selector_nonempty from Multiflow.Existence.Reductions.DoubleCliqueUnitExpansion
attribute [local instance] selector_nonempty

noncomputable def project (p : Path (net G c)) : Path G where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  same := p.same
  steps := mapSteps (parent G c) p.steps
  walksTo := project_walk _ _ _ p.walksTo
  simple := by simpa using p.simple

noncomputable def lift (s : Selectors G c) (p : Path G) : Path (net G c) where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  same := p.same
  steps := mapSteps (fun e => index G c e (s e)) p.steps
  walksTo := lift_walk _ _ _ _ p.walksTo
  simple := by simpa using p.simple

private theorem project_used (p : Path (net G c)) (e : Fin G.nE) :
    (project G c p).uses e = true ↔ ∃ j : Fiber G c e, p.uses (index G c e j) = true := by
  simp only [Path.uses,project,mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨⟨v,j⟩,rfl⟩ := (Fintype.equivFin (Copies G c)).surjective a
    change parent G c (index G c v j) = e at he
    rw [parent_index] at he
    subst v
    exact ⟨j,ha⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,hj,parent_index G c e j⟩

private theorem lift_used (s : Selectors G c) (p : Path G) (e : Fin G.nE) (j : Fiber G c e) :
    (lift G c s p).uses (index G c e j) = true ↔ p.uses e = true ∧ s e = j := by
  simp only [Path.uses,lift,mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    have he := congrArg (parent G c) h
    simp only [parent_index] at he
    subst a
    have eq := (Fintype.equivFin (Copies G c)).injective h
    exact ⟨ha,(Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq⟩
  · rintro ⟨ha,h⟩
    exact ⟨e,ha,congrArg _ h⟩

private noncomputable def packet (p : Path G) (w : ℝ) : Packing (net G c) :=
  (Finset.univ : Finset (Selectors G c)).toList.map
    (fun s => (lift G c s p,w / Fintype.card (Selectors G c)))

private theorem packet_edgeLoad (p : Path G) (w : ℝ) (e) (j : Fiber G c e) :
    edgeLoad (packet G c p w) (index G c e j) =
      (if p.uses e then w else 0) / (Fintype.card (Fiber G c e) : ℝ) := by
  classical
  simp only [edgeLoad,packet,List.map_map,Function.comp_def,Finset.sum_map_toList,lift_used]
  by_cases h : p.uses e = true
  · simpa only [h,true_and,if_true] using uniform G c e j w
  · simp [h]

private theorem packet_mass (p : Path G) (w : ℝ) :
    mass (packet G c p w) = w := by
  classical
  have hn : (Fintype.card (Selectors G c) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mass,packet,List.map_map,Function.comp_def,Finset.sum_map_toList,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  generalize hs : (Fintype.card (Selectors G c) : ℝ) = q at hn ⊢
  field_simp [hn]

/-- Average over one choice of a copy per original edge. The resulting
stock splits every old edgeLoad equally between that edge's copies. -/
noncomputable def liftPacking (F : Packing G) : Packing (net G c) :=
  F.flatMap (fun z => packet G c z.1 z.2)

theorem lift_edgeLoad (F : Packing G) (e) (j : Fiber G c e) :
    edgeLoad (liftPacking G c F) (index G c e j) = edgeLoad F e / (Fintype.card (Fiber G c e) : ℝ) := by
  induction F with
  | nil => simp [liftPacking,edgeLoad]
  | cons z F ih =>
    change edgeLoad (packet G c z.1 z.2 ++ liftPacking G c F) _ = _
    have app (P Q : Packing (net G c)) (i) : edgeLoad (P ++ Q) i = edgeLoad P i + edgeLoad Q i := by
      simp [edgeLoad]
    rw [app,packet_edgeLoad,ih]
    change _ = ((if z.1.uses e then z.2 else 0) + edgeLoad F e) / _
    rw [add_div]

theorem lift_mass (F : Packing G) : mass (liftPacking G c F) = mass F := by
  induction F with
  | nil => rfl
  | cons z F ih =>
    have app (P Q : Packing (net G c)) : mass (P ++ Q) = mass P + mass Q := by simp [mass]
    change mass (packet G c z.1 z.2 ++ liftPacking G c F) = _
    rw [app,packet_mass,ih]
    rfl

theorem lift_feasible (F : Packing G) (feas : Valid c F) :
    Valid (cap G c) (liftPacking G c F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact div_nonneg (feas.1 a ha) (Nat.cast_nonneg _)
  · intro j
    obtain ⟨⟨e,i⟩,rfl⟩ := (Fintype.equivFin (Copies G c)).surjective j
    change edgeLoad (liftPacking G c F) (index G c e i) ≤ _
    rw [lift_edgeLoad]
    by_cases h : c e = 0
    · simpa [cap,Fiber,h,parent,Equiv.symm_apply_apply] using feas.2 e
    · have pos : 0 < c e := Nat.pos_of_ne_zero h
      have one : 1 ≤ c e := pos
      have le := (div_le_one (Nat.cast_pos.mpr pos : (0:ℝ) < c e)).mpr (feas.2 e)
      simpa [cap,Fiber,h,max_eq_right one,parent] using le

/-- Projecting preserves the list of packing weights and both endpoints. -/
noncomputable def projectPacking (F : Packing (net G c)) : Packing G :=
  F.map (fun z => (project G c z.1,z.2))

theorem project_mass (F : Packing (net G c)) : mass (projectPacking G c F) = mass F := by
  simp [mass,projectPacking,project,List.map_map,Function.comp_def]

private theorem project_load_le (F : Packing (net G c)) (nn : ∀ z ∈ F, 0 ≤ z.2) (e) :
    edgeLoad (projectPacking G c F) e ≤ ∑ j : Fiber G c e, edgeLoad F (index G c e j) := by
  classical
  induction F with
  | nil => simp [projectPacking,edgeLoad]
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
    change (if (project G c z.1).uses e then z.2 else 0) + edgeLoad (projectPacking G c F) e ≤
      ∑ j, (w j + edgeLoad F (index G c e j))
    rw [Finset.sum_add_distrib]
    exact add_le_add head tail

theorem project_feasible (F : Packing (net G c)) (feas : Valid (cap G c) F) :
    Valid c (projectPacking G c F) := by
  refine ⟨?_,fun e => (project_load_le G c F feas.1 e).trans ?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact feas.1 a ha
  · apply (Finset.sum_le_sum (fun j _ => feas.2 (index G c e j))).trans
    by_cases h : c e = 0
    · simp [cap,h]
    · have one : 1 ≤ c e := Nat.pos_of_ne_zero h
      simp [cap,h,Fiber,max_eq_right one]

theorem project_grid {k : ℕ} (F : Packing (net G c)) (grid : Grid k F) :
    Grid k (projectPacking G c F) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact grid a ha


end Parallel

namespace Positive
open PrunedEdges (net cap original code original_code original_injective original_pos)
open UnitExpansion (mapSteps)
open private project_walk lift_walk from Multiflow.Algorithm.TightEdges.DoubleCliquePrunedEdges
noncomputable def project (q : Path (net G c)) : Path G where
  src := q.src
  dst := q.dst
  distinct := q.distinct
  same := q.same
  steps := mapSteps (original G c) q.steps
  walksTo := project_walk G c _ q.walksTo
  simple := by simpa using q.simple

theorem route_survives (p : Path G) (active : ∀ e, p.uses e = true → 0 < c e) :
    ∃ q : Path (net G c), project G c q = p := by
  rcases p with ⟨s,t,ne,same,xs,hw,hs⟩
  obtain ⟨ys,walk,hm⟩ := lift_walk G c xs hw (fun e he => active e (List.contains_iff_mem.mpr he))
  subst xs
  let q : Path (net G c) := ⟨s,t,ne,same,ys,walk,by simpa using hs⟩
  exact ⟨q,rfl⟩

private theorem uses_original (q : Path (net G c)) (j) :
    (project G c q).uses (original G c j) = q.uses j := by
  apply Bool.eq_iff_iff.mpr
  simp only [Path.uses,project,UnitExpansion.mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩
    rwa [(original_injective G c h)] at ha
  · intro h
    exact ⟨j,h,rfl⟩

private theorem unused_at_zero (q : Path (net G c)) {e} (dead : c e = 0) :
    (project G c q).uses e = false := by
  cases hu : (project G c q).uses e with
  | false => rfl
  | true =>
    simp only [Path.uses,project,UnitExpansion.mapSteps_edges,List.contains_iff_mem,List.mem_map] at hu
    obtain ⟨j,_,rfl⟩ := hu
    have := original_pos G c j
    omega

noncomputable def projectPacking (F : Packing (net G c)) : Packing G :=
  F.map (fun z => (project G c z.1,z.2))

theorem project_edgeLoad (F : Packing (net G c)) (j) :
    edgeLoad (projectPacking G c F) (original G c j) = edgeLoad F j := by
  simp [edgeLoad,projectPacking,List.map_map,Function.comp_def,uses_original]

theorem project_mass (F : Packing (net G c)) : mass (projectPacking G c F) = mass F := by
  simp [mass,projectPacking,project,List.map_map,Function.comp_def]

theorem project_feasible (F : Packing (net G c)) (feas : Valid (cap G c) F) :
    Valid c (projectPacking G c F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact feas.1 a ha
  · intro e
    by_cases pos : 0 < c e
    · simpa only [← project_edgeLoad G c,cap,original_code] using feas.2 (code G c e pos)
    · have dead := Nat.eq_zero_of_not_pos pos
      simp [edgeLoad,projectPacking,List.map_map,Function.comp_def,unused_at_zero G c _ dead,dead]

private theorem active_of_weight (F : Packing G) (feas : Valid c F)
    (z : Path G × ℝ) (hz : z ∈ F) (hw : 0 < z.2) (e) (hu : z.1.uses e = true) :
    0 < c e := by
  let contribution (a : Path G × ℝ) := if a.1.uses e then a.2 else 0
  have nn (x) (hx : x ∈ F.map contribution) : 0 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    unfold contribution
    split
    · exact feas.1 a ha
    · exact le_rfl
  have bound := List.single_le_sum nn (contribution z) (List.mem_map_of_mem hz)
  change (if z.1.uses e then z.2 else 0) ≤ edgeLoad F e at bound
  rw [if_pos hu] at bound
  exact_mod_cast hw.trans_le (bound.trans (feas.2 e))

private theorem lift_supported (F : Packing G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (active : ∀ z ∈ F, 0 < z.2 → ∀ e, z.1.uses e = true → 0 < c e) :
    ∃ U : Packing (net G c), (∀ z ∈ U, 0 ≤ z.2) ∧ mass U = mass F ∧
      ∀ j, edgeLoad U j = edgeLoad F (original G c j) := by
  induction F with
  | nil => exact ⟨[],by simp,rfl,fun _ => rfl⟩
  | cons z F ih =>
    obtain ⟨U,un,uv,ul⟩ := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
      (fun a ha => active a (List.mem_cons_of_mem _ ha))
    have nonneg := nn z List.mem_cons_self
    by_cases hw : z.2 = 0
    · refine ⟨U,un,?_,?_⟩
      · simpa [mass,hw] using uv
      · intro j
        simpa [edgeLoad,hw] using ul j
    · obtain ⟨q,hq⟩ := route_survives G c z.1
        (active z List.mem_cons_self (lt_of_le_of_ne nonneg (Ne.symm hw)))
      refine ⟨(q,z.2)::U,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact nonneg
        · exact un a h
      · change z.2 + mass U = z.2 + mass F
        rw [uv]
      · intro j
        change (if q.uses j then z.2 else 0) + edgeLoad U j =
          (if z.1.uses (original G c j) then z.2 else 0) + edgeLoad F (original G c j)
        rw [← hq,uses_original,ul]

theorem lift_feasible (F : Packing G) (feas : Valid c F) :
    ∃ U : Packing (net G c), Valid (cap G c) U ∧ mass U = mass F := by
  obtain ⟨U,nn,val,loads⟩ := lift_supported G c F feas.1 (active_of_weight G c F feas)
  exact ⟨U,⟨nn,fun j => (loads j).le.trans (feas.2 _)⟩,val⟩


end Positive

open private all_one from Multiflow.Existence.Reductions.DoubleCliqueSaturatedUnitExpansion

/-- Every real competitor lifts with the same total mass to the graph having
exactly one unit edge per original capacity unit. Zero capacities give no edges. -/
theorem unitExpansion_lift (F : Packing G) (valid : Valid c F) :
    ∃ J : Packing (SaturatedUnitExpansion.graph G c), Valid (fun _ => 1) J ∧ mass J=mass F := by
  obtain ⟨J,fit,eq⟩ := Positive.lift_feasible _ _ _ (Parallel.lift_feasible G c F valid)
  exact ⟨J,all_one G c ▸ fit,eq.trans (Parallel.lift_mass G c F)⟩

/-- Every feasible unit-copy packing projects without changing weights,
including the weights of paths with additional internal terminals. -/
theorem unitExpansion_down (F : Packing (SaturatedUnitExpansion.graph G c))
    (valid : Valid (fun _ => 1) F) :
    ∃ J : Packing G, Valid c J ∧ mass J=mass F ∧ ∀ k, Grid k F → Grid k J := by
  let old := Positive.projectPacking (UnitExpansion.net G c) (UnitExpansion.cap G c) F
  have fit := Positive.project_feasible _ _ F ((all_one G c).symm ▸ valid)
  refine ⟨Parallel.projectPacking G c old,Parallel.project_feasible G c old fit,
    (Parallel.project_mass G c old).trans (Positive.project_mass _ _ F),?_⟩
  intro k grid
  apply Parallel.project_grid G c old
  intro row mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact grid x h

/-- It suffices to have a grid maximum on this particular all-one graph. -/
theorem unitExpansion_project {k : ℕ}
    (h : GridMaximum (SaturatedUnitExpansion.graph G c) (fun _ => 1) k) :
    GridMaximum G c k := by
  obtain ⟨J,vj,best,grid⟩ := h
  obtain ⟨F,valid,eq,keep⟩ := unitExpansion_down G c J vj
  refine ⟨F,valid,?_,keep k grid⟩
  intro P vp
  obtain ⟨Q,vq,same⟩ := unitExpansion_lift G c P vp
  simpa only [same,eq] using best Q vq

/-- Every inner-Eulerian input has a unit four-valent normalization that
suffices simultaneously for all denominators. -/
theorem normalize (even : InnerEuler G c) :
    ∃ (H : Network n m) (d : Fin H.nE → ℕ), Island.UnitFour H d ∧
      ∀ k, GridMaximum H d k → GridMaximum G c k := by
  obtain ⟨H,d,unit,back⟩ := normalize_unit (SaturatedUnitExpansion.graph G c)
    (SaturatedUnitExpansion.innerEuler G c even)
  exact ⟨H,d,unit,fun k opt => unitExpansion_project G c (back k opt)⟩

end Multiflow.DoubleClique.SameColourPacking
