import Multiflow.Center.Configuration.DoubleCliqueCenterDegreeBounds
import Multiflow.Center.Configuration.DoubleCliqueCenterLocalPairing

/-! Count physical internal edges twice and terminal arms once in the
unit-capacity, all-center obstruction. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity
variable {n m : ℕ} {G : Network n m}

def armsAt (G : Network n m) (v : Fin G.nV) : Finset (Fin G.nE) :=
  Finset.univ.filter (fun e => ∃ t, G.Joins e v (G.terminal t))

def branching (G : Network n m) : Finset (Fin G.nV) :=
  Finset.univ.filter (fun v => (ordinaryEdgesAt G v).card = 3)

theorem ordinary_incident {v : Fin G.nV} {e : Fin G.nE} (he : e ∈ ordinaryEdgesAt G v) :
    Ordinary G v := by
  obtain ⟨oe,hl | hr⟩ := (Finset.mem_filter.mp he).2
  · exact hl ▸ oe.1
  · exact hr ▸ oe.2

/-- A four-port fork partitions into ordinary physical edges and terminal
arms. Both sets consist of edge identifiers, even with parallel edges. -/
theorem arm_ordinary_sum {c : Fin G.nE → ℕ} {v : Fin G.nV} (D : FourFork G c v)
    (one : ∀ e, c e = 1) : (armsAt G v).card + (ordinaryEdgesAt G v).card = 4 := by
  classical
  have dis : Disjoint (armsAt G v) (ordinaryEdgesAt G v) := by
    apply Finset.disjoint_left.mpr
    intro e arm edge
    obtain ⟨t, link⟩ := (Finset.mem_filter.mp arm).2
    have both := (Finset.mem_filter.mp edge).2.1
    rcases link with eq | eq
    · exact both.2 t (congrArg Prod.snd eq)
    · exact both.1 t (congrArg Prod.fst eq)
  have union : armsAt G v ∪ ordinaryEdgesAt G v = Finset.univ.map D.arm := by
    ext e
    rw [Finset.mem_union, Finset.mem_map]
    constructor
    · intro h
      have inc : (G.edge e).1 = v ∨ (G.edge e).2 = v := by
        rcases h with h | h
        · obtain ⟨_, h | h⟩ := (Finset.mem_filter.mp h).2
          · exact .inl (congrArg Prod.fst h)
          · exact .inr (congrArg Prod.snd h)
        · exact (Finset.mem_filter.mp h).2.2
      obtain ⟨j,eq⟩ := D.cover e (by rw [one]; decide) inc
      exact ⟨j,Finset.mem_univ _,eq⟩
    · rintro ⟨i,_,rfl⟩
      by_cases h : ∃ t, D.neighbor i = G.terminal t
      · obtain ⟨t,eq⟩ := h
        exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t,eq ▸ D.joined i⟩)
      · have oi : Ordinary G (D.neighbor i) := fun t eq => h ⟨t,eq⟩
        right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases D.joined i with eq | eq <;> simp only [IsOrdinaryEdge,eq]
        · exact ⟨⟨D.ordinary,oi⟩,Or.inl trivial⟩
        · exact ⟨⟨oi,D.ordinary⟩,Or.inr trivial⟩
  rw [← Finset.card_union_of_disjoint dis, union, Finset.card_map, Finset.card_univ]
  decide

/-- Internal-edge handshaking in the physical graph. Loop removal is only
needed on ordinary edges because the local degree counts each edge once. -/
theorem internal_handshake (G : Network n m)
    (loopless : ∀ e, IsOrdinaryEdge G e → (G.edge e).1 ≠ (G.edge e).2) :
    ∑ v, (ordinaryEdgesAt G v).card =
      2 * (Finset.univ.filter (IsOrdinaryEdge G)).card := by
  classical
  simp only [ordinaryEdgesAt, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : IsOrdinaryEdge G e
  · have ne := loopless e h
    simp only [h, true_and, if_true, mul_one]
    have term (v : Fin G.nV) : (if (G.edge e).1 = v ∨ (G.edge e).2 = v then 1 else 0 : ℕ) =
        (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0) := by
      by_cases a : (G.edge e).1 = v <;> by_cases b : (G.edge e).2 = v <;> simp_all
    simp [term,Finset.sum_add_distrib]
  · simp [h]

variable (B : UniqueCenterFailure n m)

theorem UniqueCenterFailure.branching_count (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (t : Terminal n m) :
    0 < (branching B.G).card ∧ Even (branching B.G).card := by
  classical
  obtain ⟨v,ov,e,term,uniq⟩ := B.single_terminal_arm dual
  obtain ⟨D⟩ := B.at_vertex dual t v ov
  have arms : armsAt B.G v = {e} := by
    ext f
    simp only [armsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨uniq _,fun eq => eq ▸ term⟩
  have count := arm_ordinary_sum D B.one
  rw [arms, Finset.card_singleton] at count
  refine ⟨Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩, ?_⟩
  have even := internal_handshake B.G (fun e oe eq =>
    (B.subcubic_at dual t (B.G.edge e).1 oe.1).2.2.2 e (Prod.ext rfl eq.symm))
  have per (w : Fin B.G.nV) : (ordinaryEdgesAt B.G w).card =
      (if Ordinary B.G w then 2 else 0) + (if (ordinaryEdgesAt B.G w).card = 3 then 1 else 0) := by
    by_cases hw : Ordinary B.G w
    · have bounds := B.ordinary_degree_bounds dual red blue t w hw
      simp only [hw,if_true]
      split <;> omega
    · have empty : ordinaryEdgesAt B.G w = ∅ := by
        ext e
        exact ⟨fun mem => (hw (ordinary_incident mem)).elim, fun mem => by simp at mem⟩
      simp [hw,empty]
  rw [Finset.sum_congr rfl (fun w _ => per w)] at even
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at even
  have twice : (∑ w, if Ordinary B.G w then 2 else 0 : ℕ) =
      2 * (Finset.univ.filter (Ordinary B.G)).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split <;> rfl
  rw [twice] at even
  change Even (Finset.univ.filter (fun w => (ordinaryEdgesAt B.G w).card = 3)).card
  rw [Nat.even_iff]
  omega

/-- Every all-center obstruction has at least two distinct ordinary
degree-three vertices (equivalently, two distinct single-arm sites). -/
theorem UniqueCenterFailure.two_branching_vertices (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (t : Terminal n m) :
    ∃ u v : Fin B.G.nV, u ≠ v ∧ Ordinary B.G u ∧ Ordinary B.G v ∧
      (ordinaryEdgesAt B.G u).card = 3 ∧ (ordinaryEdgesAt B.G v).card = 3 := by
  obtain ⟨pos, k, hk⟩ := B.branching_count dual red blue t
  have two : 1 < (branching B.G).card := by omega
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp two
  have ord (w) (h : w ∈ branching B.G) : Ordinary B.G w := by
    have three := (Finset.mem_filter.mp h).2
    have pos : 0 < (ordinaryEdgesAt B.G w).card := by omega
    obtain ⟨e,eh⟩ := Finset.card_pos.mp pos
    exact ordinary_incident eh
  exact ⟨u,v,ne,ord u hu,ord v hv,(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2⟩

end
end Multiflow.DoubleClique.Island
