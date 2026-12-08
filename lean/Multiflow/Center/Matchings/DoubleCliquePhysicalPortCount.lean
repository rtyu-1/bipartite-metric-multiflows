import Multiflow.Algorithm.FlowAssembly.DoubleCliqueLocalPortLayout
import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalSpectrum

/-! Count the distinct incident physical edges by their local slots, then
transport a finite canonical layout to the numerical indices of the spectrum. -/
namespace Karzanov.DoubleClique.CanonicalCuts
open Island

/-- The slots in K enumerate exactly the incident edges of a specified class.
Both embeddings refer to the same physical edge identifiers. -/
theorem physical_port_count {E I J S : Type*} [Fintype E] [DecidableEq S]
    (edge : E ↪ I) (left right : E → S) (v : S) (different : ∀ e, left e ≠ right e)
    (K : Finset J) (slot : J ↪ I)
    (cover : ∀ e, left e=v ∨ right e=v → ∃ k∈K, slot k=edge e)
    (realize : ∀ k∈K, ∃ e, slot k=edge e ∧ (left e=v ∨ right e=v)) :
    (∑ e, ((if left e=v then 1 else 0)+(if right e=v then 1 else 0))) = K.card := by
  classical
  let ends := Finset.univ.filter (fun e => left e=v ∨ right e=v)
  have eq : ends.map edge=K.map slot := by
    ext i
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨k,hk,hit⟩ := cover e (Finset.mem_filter.mp he).2
      exact Finset.mem_map.mpr ⟨k,hk,hit⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨e,hit,side⟩ := realize k hk
      exact Finset.mem_map.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,side⟩,hit.symm⟩
  have once (e : E) : (if left e=v then 1 else 0) + (if right e=v then 1 else 0) =
      (if left e=v ∨ right e=v then 1 else 0 : ℕ) := by
    by_cases l : left e=v
    · have r : right e≠v := fun h => different e (l.trans h.symm)
      simp [l,r]
    · simp [l]
  calc
    _ = ends.card := by simp only [once,ends,Finset.card_filter]
    _ = K.card := by simpa only [Finset.card_map] using congrArg Finset.card eq

/-- An unoriented physical edge hits the embedded site precisely when
one of its two endpoint indices is the specified site. -/
theorem physical_incidence_iff {n m : ℕ} {G : Network n m} {S : Type*} (site : S ↪ Fin G.nV)
    {e : Fin G.nE} {l r : S} (joins : G.Joins e (site l) (site r)) (v : S) :
    (l=v ∨ r=v) ↔ (G.edge e).1=site v ∨ (G.edge e).2=site v := by
  rcases joins with h|h <;> simp only [h,site.injective.eq_iff,or_comm]

/-- A slot test on physical edge incidences suffices for the two endpoint
count used by both active and inactive degrees of a local layout. -/
theorem physical_port_count_of_joins {n m : ℕ} {G : Network n m} {E J S : Type*}
    [Fintype E] [DecidableEq S] (edge : E ↪ Fin G.nE) (site : S ↪ Fin G.nV)
    (left right : E → S) (joins : ∀ e, G.Joins (edge e) (site (left e)) (site (right e)))
    (loopless : ∀ e, (G.edge (edge e)).1 ≠ (G.edge (edge e)).2)
    (v : S) (K : Finset J) (slot : J ↪ Fin G.nE)
    (covered : ∀ e, ((G.edge (edge e)).1=site v ∨ (G.edge (edge e)).2=site v) ↔
      ∃ k∈K, slot k=edge e)
    (occupied : ∀ k∈K, slot k∈Set.range edge) :
    (∑ e, ((if left e=v then 1 else 0)+(if right e=v then 1 else 0))) = K.card := by
  have diff (e : E) : left e ≠ right e := by
    intro h
    apply loopless e
    rcases joins e with a|a <;> simp only [a,h]
  apply physical_port_count edge left right v diff K slot
  · exact fun e side => (covered e).mp ((physical_incidence_iff site (joins e) v).mp side)
  · intro k hk
    obtain ⟨e,he⟩ := occupied k hk
    exact ⟨e,he.symm,(physical_incidence_iff site (joins e) v).mpr ((covered e).mpr ⟨k,hk,he.symm⟩)⟩

variable {n m : ℕ} {G : Network n m} {A B E A' B' E' : Type*}
  [Fintype E] [DecidableEq A] [DecidableEq B]

/-- Change the names of the two site classes and of the active edges.
The underlying physical vertices, edges, and their incidences are preserved. -/
def Layout.reindex (L : Layout G A B E) [Fintype E'] [DecidableEq A'] [DecidableEq B']
    (a : A' ≃ A) (b : B' ≃ B) (e : E' ≃ E) : Layout G A' B' E' := by
  let s := Equiv.sumCongr a b
  let next := (b.trans L.next).trans b.symm
  let edges := (Equiv.sumCongr s (Equiv.sumCongr e b)).trans L.edge
  refine ⟨s.toEmbedding.trans L.site,fun v => L.ordinary (s v),fun v => L.root (s v),
    fun j => s.symm (L.left (e j)),fun j => s.symm (L.right (e j)),next,edges,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun v => L.armEdge (s v)
  · intro j
    simpa only [edges,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Sum.map_inl,
      Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using L.activeEdge (e j)
  · intro i
    simpa [edges,s,next] using L.cycleEdge (b i)
  · intro v
    have count := L.activeDegree (s v)
    rw [← Equiv.sum_comp e] at count
    simp only [Equiv.symm_apply_eq]
    cases v <;> exact count
  · intro j
    simpa only [Equiv.apply_symm_apply] using L.same (e j)
  · intro j
    simpa only [Equiv.apply_symm_apply] using L.different (e j)
  · intro i
    simpa [s,next] using L.alternate (b i)
  · intro i
    simpa [s,next] using L.second (b i)

/-- Finite index types suffice for the numerical layout in the spectrum theorem. -/
theorem Layout.hasCanonicalLayout [Fintype A] [Fintype B] (L : Layout G A B E) : HasCanonicalLayout G :=
  ⟨Fintype.card A,Fintype.card B,Fintype.card E,
    ⟨L.reindex (Fintype.equivFin A).symm (Fintype.equivFin B).symm (Fintype.equivFin E).symm⟩⟩

theorem LocalPorts.hasCanonicalLayout [Fintype A] [Fintype B] (P : LocalPorts G A B) : HasCanonicalLayout G := by
  obtain ⟨L⟩ := P.layout
  exact L.hasCanonicalLayout

end Karzanov.DoubleClique.CanonicalCuts
