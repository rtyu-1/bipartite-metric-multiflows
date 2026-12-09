import Multiflow.Existence.Splitting.DoubleCliqueNoSleeves

/-! Direct terminal-to-terminal edges form an independent integral stock.
Their contribution is the same offset for every pinned potential. -/
namespace Multiflow.DoubleClique.NoSleeves

open Island
variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

noncomputable def directEdges : Finset (Fin G.nE) := by
  classical
  exact Finset.univ.filter fun e => ∃ s t, G.edge e = (G.terminal s,G.terminal t)

private theorem mem_direct (e : Fin G.nE) :
    e ∈ directEdges G ↔ ∃ s t, G.edge e = (G.terminal s,G.terminal t) := by
  classical
  simp [directEdges]

noncomputable def residual (e : Fin G.nE) : ℕ :=
  if e ∈ directEdges G then 0 else c e

theorem residual_noDirect : NoDirect (residual G c) := by
  intro e s t adj
  have mem : e ∈ directEdges G := (mem_direct G e).mpr (by
    rcases adj with h|h
    · exact ⟨s,t,h⟩
    · exact ⟨t,s,h⟩)
  simp [residual,mem]

private theorem disjoint_incidence {e} (hd : e ∈ directEdges G) {v} (ord : CutParity.Ordinary G v) :
    (G.edge e).1 ≠ v ∧ (G.edge e).2 ≠ v := by
  obtain ⟨s,t,h⟩ := (mem_direct G e).mp hd
  simpa only [h] using And.intro (ord s).symm (ord t).symm

theorem residual_degree {v} (ord : CutParity.Ordinary G v) :
    degree G (residual G c) v = degree G c v := by
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ directEdges G
  · obtain ⟨l,r⟩ := disjoint_incidence G he ord
    simp [l,r]
  · simp [residual,he]

private theorem edge_stock (e : Fin G.nE) (he : e ∈ directEdges G) :
    ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ i, load F i ≤ if i = e then (c i : ℝ) else 0) ∧
      (∀ f : Pinned G, value F = lengthOf f.val e * c e) ∧ ∀ k, OnGrid k F := by
  obtain ⟨s,t,h⟩ := (mem_direct G e).mp he
  by_cases st : s = t
  · subst t
    exact ⟨[],by simp,fun i => by by_cases hi : i = e <;> simp [load,hi],
      fun f => by simp [value,lengthOf,h,f.property,natural_self],fun _ _ ha => by simp at ha⟩
  · let r : Route G := ⟨s,t,st,[(e,G.terminal t)],⟨Or.inl h,rfl⟩,
      by simp [G.terminal_injective.ne st],by simp⟩
    refine ⟨[(r,(c e : ℝ))],by simp,?_,?_,?_⟩
    · intro i
      by_cases hi : i = e <;> simp [load,r,Route.uses,hi,Ne.symm,eq_comm]
    · intro f
      simp [value,r,lengthOf,h,f.property,natural_distance]
    · intro k z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨k*c e,by simp⟩

private theorem direct_stock (S : Finset (Fin G.nE)) (sub : S ⊆ directEdges G) :
    ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ i, load F i ≤ if i ∈ S then (c i : ℝ) else 0) ∧
      (∀ f : Pinned G, value F = ∑ e ∈ S, lengthOf f.val e * c e) ∧ ∀ k, OnGrid k F := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [load],by simp [value],fun _ _ ha => by simp at ha⟩
  | @insert e S fresh ih =>
    obtain ⟨F,nn,capf,valf,grid⟩ := ih (fun i hi => sub (Finset.mem_insert_of_mem hi))
    obtain ⟨U,un,capu,valu,ug⟩ := edge_stock G c e (sub (Finset.mem_insert_self _ _))
    refine ⟨U++F,fun z hz => (List.mem_append.mp hz).elim (un z) (nn z),?_,?_,?_⟩
    · intro i
      have bound := add_le_add (capu i) (capf i)
      by_cases hi : i = e
      · subst i
        simpa [load,fresh] using bound
      · by_cases hs : i ∈ S <;> simpa [load,hi,hs] using bound
    · intro f
      rw [Finset.sum_insert fresh,← valf,← valu]
      simp [value]
    · intro k z hz
      exact (List.mem_append.mp hz).elim (ug k z) (grid k z)

/-- Erasing the direct capacities has the same cost offset at all
pinned potentials, including loops and zero capacities. -/
private theorem correction :
    ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ i, load F i ≤ if i ∈ directEdges G then (c i : ℝ) else 0) ∧
      (∀ f : Pinned G, pinnedCost c f = pinnedCost (residual G c) f + value F) ∧
      ∀ k, OnGrid k F := by
  classical
  obtain ⟨F,nn,cap,val,grid⟩ := direct_stock G c _ (Finset.Subset.refl _)
  refine ⟨F,nn,cap,?_,grid⟩
  intro f
  have cover : directEdges G = Finset.univ.filter (fun e => e ∈ directEdges G) := by ext; simp
  rw [val f,cover]
  unfold pinnedCost dualCost
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ directEdges G <;> simp [residual,he]

theorem residual_minimizers : minimizers G (residual G c) = minimizers G c := by
  classical
  obtain ⟨F,_,_,cost,_⟩ := correction G c
  ext f
  simp only [mem_minimizers]
  constructor <;> intro h g <;> have le := h g <;> linarith [cost f,cost g]

/-- Any grid optimum for the residual capacities extends to a grid
optimum for the full problem. Each original direct edge is routed with
integer weight between its two true endpoints, or discarded if a loop. -/
theorem residual_gridOpt {k : ℕ} (dual : PinnedDuality G) (h : GridOpt G (residual G c) k) :
    GridOpt G c k := by
  classical
  obtain ⟨H,ho,hg⟩ := h
  obtain ⟨F,nn,cap,cost,grid⟩ := correction G c
  have pos := (all_minimizers_price (residual G c) dual).1
  have ne : (minimizers G (residual G c)).Nonempty := by
    apply Finset.card_pos.mp
    unfold cutScale at pos
    omega
  obtain ⟨f,hf⟩ := ne
  have hv := tight_at_minimizer (residual G c) dual ho hf
  refine ⟨H++F,⟨⟨fun z hz => (List.mem_append.mp hz).elim (ho.1.1 z) (nn z),?_⟩,?_⟩,?_⟩
  · intro e
    have bound := add_le_add (ho.1.2 e) (cap e)
    by_cases he : e ∈ directEdges G <;> simpa [load,residual,he] using bound
  · intro U uv
    have le := weakDuality (pinned_admissible f.val f.property) uv
    change value U ≤ pinnedCost c f at le
    rw [cost f,← hv] at le
    simpa [value] using le
  · intro z hz
    exact (List.mem_append.mp hz).elim (hg z) (grid k z)

end Multiflow.DoubleClique.NoSleeves
