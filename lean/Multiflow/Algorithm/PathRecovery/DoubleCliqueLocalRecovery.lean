import Multiflow.Existence.Reassembly.DoubleCliquePhysicalIsland
import Multiflow.Existence.Reassembly.DoubleCliqueSewing
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridCopies

/-! Recover the first arm, the internal walk, and the final arm of a route
in a physical doubled island. Root identifications affect only the labels:
each boundary arm retains its physical gate, outside endpoint and copy index. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing

variable {n m p q : ℕ} (G : Network n m) (U : Finset (Fin G.nV))

abbrev Copies := Fin G.nE × Bool
abbrev copyId := copyNumber G

structure Arm where
  edge : Fin G.nE
  bit : Bool
  gate : ↥U
  outside : Fin G.nV
  exterior : outside ∉ U
  joins : G.Joins edge gate.val outside

variable {G U}

def Arm.key (a : Arm G U) : Copies G := (a.edge,a.bit)

inductive CoreWalk (G : Network n m) (U : Finset (Fin G.nV)) : ↥U → ↥U → Type where
  | nil (v) : CoreWalk G U v v
  | step {v w t} (e : Fin G.nE) (b : Bool) (adj : G.Joins e v.val w.val)
      (tail : CoreWalk G U w t) : CoreWalk G U v t

namespace CoreWalk
variable {u v : ↥U}

def original : {u v : ↥U} → CoreWalk G U u v → Walk G u.val v.val
  | _, _, .nil _ => .nil _
  | _, _, .step e _ adj tail => .cons e adj (original tail)

def keys : {u v : ↥U} → CoreWalk G U u v → List (Copies G)
  | _, _, .nil _ => []
  | _, _, .step e b _ tail => (e,b) :: keys tail

theorem price_original (w : CoreWalk G U u v) (l : Fin G.nE → ℕ) :
    w.original.price l = (w.keys.map fun z => l z.1).sum := by
  induction w <;> simp_all [original,keys,Walk.price]

theorem internal_key (w : CoreWalk G U u v) (z : Copies G) (hz : z ∈ w.keys) :
    (G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U := by
  induction w with
  | nil => simp [keys] at hz
  | @step u v t e b adj tail ih =>
    rcases List.mem_cons.mp hz with rfl|h
    · rcases adj with h|h <;> simp [h,u.property,v.property]
    · exact ih h

def snoc {t : ↥U} (e : Fin G.nE) (b : Bool) (adj : G.Joins e v.val t.val) :
    {u : ↥U} → CoreWalk G U u v → CoreWalk G U u t
  | _, .nil _ => .step e b adj (.nil _)
  | _, .step f c h tail => .step f c h (snoc e b adj tail)

@[simp] theorem keys_snoc {t : ↥U} (w : CoreWalk G U u v)
    (e : Fin G.nE) (b : Bool) (adj : G.Joins e v.val t.val) :
    (w.snoc e b adj).keys = w.keys ++ [(e,b)] := by
  induction w with
  | nil => rfl
  | step _ _ _ tail ih => simp [snoc,keys,ih]

def reverse : {u v : ↥U} → CoreWalk G U u v → CoreWalk G U v u
  | _, _, .nil _ => .nil _
  | _, _, .step e b h tail => (reverse tail).snoc e b (Or.symm h)

@[simp] theorem keys_reverse (w : CoreWalk G U u v) : w.reverse.keys = w.keys.reverse := by
  induction w with
  | nil => rfl
  | step _ _ _ _ ih => simp [reverse,keys,ih]
end CoreWalk

structure Segment (G : Network n m) (U : Finset (Fin G.nV)) where
  first : Arm G U
  last : Arm G U
  core : CoreWalk G U first.gate last.gate

def Segment.keys (P : Segment G U) : List (Copies G) :=
  P.first.key :: P.core.keys ++ [P.last.key]

def Segment.reverse (P : Segment G U) : Segment G U := ⟨P.last,P.first,P.core.reverse⟩

@[simp] theorem Segment.reverse_keys (P : Segment G U) :
    P.reverse.keys = P.keys.reverse := by simp [keys,reverse]

variable (G U) (label : Fin G.nE → Bool → Terminal p q)

private abbrev vertex := vertexNumber G U p q
private abbrev gate (u : ↥U) : Fin (localNetwork G U label).nV :=
  vertex (p := p) (q := q) G U (.inl u)

private theorem gate_ne_root (u : ↥U) (s : Terminal p q) :
    gate G U label u ≠ (localNetwork G U label).terminal s := by
  simp [gate,vertex,localNetwork]

private theorem gate_of_nonterminal (v : Fin (localNetwork G U label).nV)
    (hn : ∀ s, v ≠ (localNetwork G U label).terminal s) : ∃ u : ↥U, v = gate G U label u := by
  obtain ⟨u,rfl⟩ := (vertex (p := p) (q := q) G U).surjective v
  cases u with
  | inl u => exact ⟨u,rfl⟩
  | inr t => exact (hn t rfl).elim

private theorem core_join {u v : ↥U} (k : Fin (localNetwork G U label).nE)
    (hj : (localNetwork G U label).Joins k (gate G U label u) (gate G U label v)) :
    G.Joins ((copyId G).symm k).1 u.val v.val := by
  obtain ⟨⟨e,b⟩,rfl⟩ := (copyId G).surjective k
  rcases hj with h|h
  all_goals
    simp only [copyId,localNetwork,gate,vertex,Equiv.symm_apply_apply,
      Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h ⊢
    by_cases h₁ : (G.edge e).1 ∈ U <;> by_cases h₂ : (G.edge e).2 ∈ U <;>
      simp [endpoint,h₁,h₂,Subtype.ext_iff] at h
    rcases h with ⟨h₁,h₂⟩
    simp [Network.Joins,Prod.ext_iff,h₁,h₂]

private theorem boundary_join (k : Fin (localNetwork G U label).nE) (t : Terminal p q) (v)
    (hj : (localNetwork G U label).Joins k ((localNetwork G U label).terminal t) v)
    (ne : v ≠ (localNetwork G U label).terminal t) :
    ∃ a : Arm G U, copyId G a.key = k ∧ label a.edge a.bit = t ∧ v = gate G U label a.gate := by
  obtain ⟨⟨e,b⟩,rfl⟩ := (copyId G).surjective k
  rcases hj with h|h
  all_goals
    simp only [copyId,localNetwork,Equiv.symm_apply_apply,Prod.mk.injEq] at h
    by_cases h₁ : (G.edge e).1 ∈ U <;> by_cases h₂ : (G.edge e).2 ∈ U <;>
      simp [endpoint,h₁,h₂] at h
  all_goals
    first
    | obtain ⟨h,rfl⟩ := h
      exact ⟨⟨e,b,⟨_,h₂⟩,_,h₁,Or.inr rfl⟩,rfl,h,rfl⟩
    | obtain ⟨rfl,h⟩ := h
      exact ⟨⟨e,b,⟨_,h₁⟩,_,h₂,Or.inl rfl⟩,rfl,h,rfl⟩
    | obtain ⟨rfl,rfl⟩ := h
      exact (ne rfl).elim

private abbrev LocalSteps := List (Fin (localNetwork G U label).nE × Fin (localNetwork G U label).nV)

private theorem strip_to_root (xs : LocalSteps G U label) (u : ↥U) (t : Terminal p q)
    (walk : (localNetwork G U label).WalksTo (gate G U label u) xs ((localNetwork G U label).terminal t))
    (inside : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ s, v ≠ (localNetwork G U label).terminal s) :
    ∃ (a : Arm G U) (w : CoreWalk G U u a.gate), label a.edge a.bit = t ∧
      xs.map Prod.fst = (w.keys ++ [a.key]).map (copyId G) := by
  induction xs generalizing u with
  | nil => exact (gate_ne_root G U label u t walk).elim
  | cons z xs ih =>
    cases xs with
    | nil =>
      have eq : z.2 = (localNetwork G U label).terminal t := walk.2
      have adj := walk.1
      rw [eq] at adj
      obtain ⟨a,hk,ht,hv⟩ := boundary_join G U label z.1 t (gate G U label u) (Or.symm adj)
        (gate_ne_root G U label u t)
      have hu : u = a.gate := Sum.inl.inj ((vertex G U).injective hv)
      subst u
      exact ⟨a,.nil _,ht,by simp [CoreWalk.keys,hk]⟩
    | cons z' xs =>
      have nt : ∀ s, z.2 ≠ (localNetwork G U label).terminal s :=
        inside z.2 List.mem_cons_self
      obtain ⟨v,hv⟩ := gate_of_nonterminal G U label z.2 nt
      have adj := walk.1
      have tail := walk.2
      rw [hv] at adj tail
      obtain ⟨a,w,ht,keys⟩ := ih v tail (fun _ h => inside _ (List.mem_cons_of_mem _ h))
      let zkey := (copyId G).symm z.1
      refine ⟨a,.step zkey.1 zkey.2 (core_join G U label z.1 adj) w,ht,?_⟩
      simp [CoreWalk.keys,zkey,keys]

/-- Every legal route on a doubled island is a boundary arm, a walk entirely
on original vertices inside the island, and another boundary arm. Their
ordered list of physical copies agrees exactly with the input route. -/
theorem recover_route (r : Route (localNetwork G U label)) :
    ∃ P : Segment G U, label P.first.edge P.first.bit = r.src ∧
      label P.last.edge P.last.bit = r.dst ∧ r.steps.map Prod.fst = P.keys.map (copyId G) := by
  have walk := r.walksTo
  have simpV := r.simple
  have inside := r.interior
  cases h : r.steps with
  | nil =>
    rw [h] at walk
    exact (r.distinct ((localNetwork G U label).terminal_injective walk)).elim
  | cons z xs =>
    rw [h] at walk simpV inside
    have ne : z.2 ≠ (localNetwork G U label).terminal r.src := by
      have hn := (List.nodup_cons.mp simpV).1
      rintro eq
      exact hn (List.mem_cons.mpr (Or.inl eq.symm))
    obtain ⟨a,hk,hs,hg⟩ := boundary_join G U label z.1 r.src z.2 walk.1 ne
    have tail := walk.2
    rw [hg] at tail
    have ordinary (v) (hv : v ∈ (xs.map Prod.snd).dropLast) (s) : v ≠ (localNetwork G U label).terminal s := by
      cases xs with
      | nil => simp at hv
      | cons _ _ => exact inside v (List.mem_cons_of_mem _ hv) s
    obtain ⟨b,w,ht,keys⟩ := strip_to_root G U label xs a.gate r.dst tail ordinary
    exact ⟨⟨a,b,w⟩,hs,ht,by simp [Segment.keys,keys,hk]⟩

end Multiflow.DoubleClique.CutParity.Recovery
