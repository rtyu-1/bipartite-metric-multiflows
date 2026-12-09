import Multiflow.Existence.Reassembly.DoubleCliquePhysicalIsland
import Multiflow.Model.Duality.DoubleCliqueOptimalPrice

/-! Connected components of ordinary vertices after cutting every edge
on which a minimum pinned potential changes. -/
namespace Multiflow.DoubleClique.CutParity

variable {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

def Ordinary (v : Fin G.nV) : Prop := ∀ t, v ≠ G.terminal t

/-- Reachability in the original supply multigraph through ordinary
vertices and physical edges of zero aggregate cut length. -/
inductive ZeroReach (base : Fin G.nV) : Fin G.nV → Prop where
  | start (ordinary : Ordinary G base) : ZeroReach base base
  | step {u v} (prev : ZeroReach base u) (e : Fin G.nE) (adj : G.Joins e u v)
      (zero : Island.cutLength c e = 0) (ordinary : Ordinary G v) : ZeroReach base v

noncomputable def zeroComponent (base : Fin G.nV) : Finset (Fin G.nV) := by
  classical
  exact Finset.univ.filter (ZeroReach G c base)

theorem mem_zeroComponent {u v} : v ∈ zeroComponent G c u ↔ ZeroReach G c u v := by
  classical
  simp [zeroComponent]

theorem zeroComponent_self {u} (ordinary : Ordinary G u) : u ∈ zeroComponent G c u :=
  (mem_zeroComponent G c).mpr (.start ordinary)

theorem zeroComponent_ordinary {u v} (hv : v ∈ zeroComponent G c u) : Ordinary G v := by
  cases (mem_zeroComponent G c).mp hv <;> assumption

private theorem walksTo_snoc {u v w : Fin G.nV} {e : Fin G.nE}
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u xs v) (adj : G.Joins e v w) :
    G.WalksTo u (xs ++ [(e,w)]) w := by
  induction xs generalizing u with
  | nil => exact ⟨walk ▸ adj, rfl⟩
  | cons x xs ih => exact ⟨walk.1, ih walk.2⟩

/-- The witness from reachability is a physical walk whose every visited
vertex belongs to the very same component. -/
theorem zeroComponent_connected (base : Fin G.nV) (v : ↥(zeroComponent G c base)) :
    ∃ xs, G.WalksTo base xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ zeroComponent G c base := by
  have reach := (mem_zeroComponent G c).mp v.property
  generalize heq : v.val = target at reach ⊢
  clear heq v
  induction reach with
  | start ordinary => exact ⟨[], rfl, by simp⟩
  | @step u v prev e adj zero ordinary ih =>
    obtain ⟨xs, walk, inside⟩ := ih
    refine ⟨xs ++ [(e,v)], walksTo_snoc G xs walk adj, ?_⟩
    intro w hw
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact inside w hw
    · exact (mem_zeroComponent G c).mpr (.step prev e adj zero ordinary)

/-- Every minimizing potential is constant on each ordinary zero component. -/
theorem zeroComponent_constant {base v} (hv : v ∈ zeroComponent G c base)
    (f : Island.Pinned G) (hf : f ∈ Island.minimizers G c) : f.val base = f.val v := by
  have reach := (mem_zeroComponent G c).mp hv
  clear hv
  induction reach with
  | start => rfl
  | step _ e adj zero _ ih =>
    have same := (Island.cutLength_zero_iff c e).mp zero f hf
    rcases adj with h | h
    · exact ih.trans (by simpa only [h] using same)
    · exact ih.trans (by simpa only [h] using same.symm)

theorem zero_of_internal_edge (base : Fin G.nV) (e : Fin G.nE)
    (h₁ : (G.edge e).1 ∈ zeroComponent G c base)
    (h₂ : (G.edge e).2 ∈ zeroComponent G c base) : Island.cutLength c e = 0 := by
  apply (Island.cutLength_zero_iff c e).mpr
  intro f hf
  exact (zeroComponent_constant G c h₁ f hf).symm.trans (zeroComponent_constant G c h₂ f hf)

/-- Even if a long detour is available, endpoints separated by a positive
cut edge have disjoint zero components. -/
theorem positive_edge_components_disjoint (e : Fin G.nE) (hp : 0 < Island.cutLength c e) :
    Disjoint (zeroComponent G c (G.edge e).1) (zeroComponent G c (G.edge e).2) := by
  apply Finset.disjoint_left.mpr
  intro v hv₁ hv₂
  apply hp.ne'
  apply (Island.cutLength_zero_iff c e).mpr
  intro f hf
  exact (zeroComponent_constant G c hv₁ f hf).trans (zeroComponent_constant G c hv₂ f hf).symm

/-- An edge from the component to a different ordinary vertex has positive
length. Boundary edges to true terminals need no such restriction. -/
theorem positive_of_ordinary_crossing {base u v} (e : Fin G.nE) (adj : G.Joins e u v)
    (hu : u ∈ zeroComponent G c base) (hv : v ∉ zeroComponent G c base)
    (ordinary : Ordinary G v) : 0 < Island.cutLength c e := by
  apply Nat.pos_of_ne_zero
  intro zero
  exact hv ((mem_zeroComponent G c).mpr (.step ((mem_zeroComponent G c).mp hu) e adj zero ordinary))

/-- Instantiate the doubled physical island directly from an ordinary
original vertex. The labels determine where boundary stubs attach. -/
noncomputable def zeroComponentIsland (base : Fin G.nV) (ordinary : Ordinary G base)
    (label : Fin G.nE → Bool → Terminal p q) :
    Island.LocalIsland (localNetwork G (zeroComponent G c base) label) :=
  physicalIsland G _ label ⟨base, zeroComponent_self G c ordinary⟩ (zeroComponent_connected G c base)

end Multiflow.DoubleClique.CutParity
