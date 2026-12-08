import Multiflow.Model.Networks.Paths

/-! Deterministic positive-support path search for the arc-LP decomposition.
The reached set grows backwards from the sink. Each new vertex stores a
simple suffix along actual oriented edges; loops never enter the tree. -/
namespace Multiflow.AlgorithmFlow

open ThreeTerminal ThreeTerminal.Paths
variable {V E : Type} [DecidableEq V] [DecidableEq E]

private def select {α : Type} (p : α → Prop) [DecidablePred p] :
    (xs : List α) → (∃ x ∈ xs, p x) → {x // p x}
  | [], h => False.elim (by simp at h)
  | x :: xs, h => if hx : p x then ⟨x, hx⟩ else select p xs (by
      obtain ⟨y,hy,hp⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (hx hp)
      · exact ⟨_,hy,hp⟩)

structure Simple (tail head : E → V) (c : E → Nat) (s t : V) where
  edges : List E
  walk : Walk tail head c s t edges
  simple : (s :: edges.map head).Nodup

omit [DecidableEq E] in
private theorem crossing {tail head : E → V} {c : E → Nat} (S : Finset V)
    {u v es} (w : Walk tail head c u v es) (outside : u ∉ S) (inside : v ∈ S) :
    ∃ e, 0 < c e ∧ tail e ∉ S ∧ head e ∈ S := by
  induction w with
  | nil => exact False.elim (outside inside)
  | cons e hp w ih =>
    by_cases h : head e ∈ S
    · exact ⟨e,hp,outside,h⟩
    · exact ih h inside

/-- The negative result proves that no positive directed path exists. -/
inductive Search (tail head : E → V) (c : E → Nat) (s t : V) where
  | found (path : Simple tail head c s t)
  | blocked (closed : ¬ ∃ es, Walk tail head c s t es)

private def grow [Fintype V] (tail head : E → V) (c : E → Nat)
    (live : E → Bool) (agree : ∀ e, live e=true ↔ 0<c e) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (S : Finset V) (sink : t ∈ S)
    (tree : ∀ v ∈ S, {p : Simple tail head c v t // ∀ x ∈ p.edges.map head, x ∈ S}) :
    Search tail head c s t :=
  if hs : s ∈ S then .found (tree s hs).val else
    let eligible := fun e => live e=true ∧ tail e ∉ S ∧ head e ∈ S
    if hit : ∃ e ∈ edges, eligible e then
      let next := select eligible edges hit
      let e := next.val
      have he : 0 < c e ∧ tail e ∉ S ∧ head e ∈ S := ⟨(agree e).mp next.property.1,next.property.2⟩
      let suffix := tree (head e) he.2.2
      let more := insert (tail e) S
      let tree' (v : V) (hv : v ∈ more) :
          {p : Simple tail head c v t // ∀ x ∈ p.edges.map head, x ∈ more} :=
        if h : v = tail e then h ▸ (⟨⟨e :: suffix.val.edges,
          .cons e he.1 suffix.val.walk, by
            apply List.nodup_cons.mpr
            refine ⟨?_,suffix.val.simple⟩
            intro hm
            rcases List.mem_cons.mp hm with eq | hm
            · exact he.2.1 (eq ▸ he.2.2)
            · exact he.2.1 (suffix.property _ hm)⟩, by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Finset.mem_insert_of_mem he.2.2
            · exact Finset.mem_insert_of_mem (suffix.property _ hx)⟩ :
          {p : Simple tail head c (tail e) t // ∀ x ∈ p.edges.map head, x ∈ more})
        else
          let old := tree v ((Finset.mem_insert.mp hv).resolve_left h)
          ⟨old.val,fun x hx => Finset.mem_insert_of_mem (old.property x hx)⟩
      grow tail head c live agree s t edges allEdges more (Finset.mem_insert_of_mem sink) tree'
    else .blocked (by
      rintro ⟨es,w⟩
      obtain ⟨e,h⟩ := crossing S w hs sink
      exact hit ⟨e,allEdges e,(agree e).mpr h.1,h.2⟩)

termination_by Fintype.card V - S.card
decreasing_by
  have growSize := Finset.card_insert_of_not_mem he.2.1
  have bound := Finset.card_le_univ more
  change Fintype.card V - more.card < Fintype.card V - S.card
  change more.card = S.card + 1 at growSize
  omega

/-- Search from the true sink backwards. Each success adds a previously
unreached vertex; an unsuccessful scan separates the source from the sink. -/
private def searchOn [Fintype V] (tail head : E → V) (c : E → Nat)
    (live : E → Bool) (agree : ∀ e,live e=true ↔ 0<c e) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges) : Search tail head c s t :=
  grow tail head c live agree s t edges allEdges {t} (by simp) (by
    intro v hv
    have h : v = t := Finset.mem_singleton.mp hv
    subst v
    exact ⟨⟨[],.nil _,by simp⟩,by simp⟩)

/-- Search a supplied Boolean arc-support table. The numeric capacity occurs
only in the erased reachability certificate for the result. -/
def searchSupport [Fintype V] (tail head : E → V) (c : E → Nat)
    (live : E → Bool) (agree : ∀ e,live e=true ↔ 0<c e) (s t : V)
    (edges : List E) (allEdges : ∀ e,e ∈ edges) : Search tail head c s t :=
  searchOn tail head c live agree s t edges allEdges

def search [Fintype V] (tail head : E → V) (c : E → Nat) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges) : Search tail head c s t :=
  searchOn tail head c (fun e=>decide (0<c e)) (fun _=>by simp) s t edges allEdges

/-- For physical path restoration the support already consists of Boolean
edge IDs. The walk's numerical capacity serves as a proof index only. -/
def positivePathOn [Fintype V] (tail head : E → V) (c : E → Nat)
    (live : E → Bool) (agree : ∀ e,live e=true ↔ 0<c e) (s t : V)
    (edges : List E) (allEdges : ∀ e,e∈edges)
    (reachable : ∃ es, Walk tail head c s t es) : Simple tail head c s t :=
  match searchOn tail head c live agree s t edges allEdges with
  | .found p => p
  | .blocked no => False.elim (no reachable)

/-- The reachable case returns its actual physical edge sequence. -/
def positivePath [Fintype V] (tail head : E → V) (c : E → Nat) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (reachable : ∃ es, Walk tail head c s t es) : Simple tail head c s t :=
  match search tail head c s t edges allEdges with
  | .found p => p
  | .blocked no => False.elim (no reachable)

end Multiflow.AlgorithmFlow
