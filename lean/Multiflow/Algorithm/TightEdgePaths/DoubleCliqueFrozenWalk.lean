import Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
import Multiflow.Existence.Reassembly.DoubleCliqueSewing
import Mathlib.Data.Finset.Card

/-! Trace a submitted system of physical unit fragments from an open end.
Internal atoms have exactly two ends, and an occupied seam is a symmetric,
fixed-point-free pairing. Erasing the current atom decreases the remaining
set. The pairing invariants prove that an open traversal never returns to
an already visited atom. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open Sewing
variable {n m a : ℕ} {G : Network n m}

abbrev End (a : ℕ) := Fin a × Bool

def flip (p : End a) : End a := (p.1,!p.2)

private theorem same_atom (p q : End a) (same : p.1 = q.1) : q = p ∨ q = flip p := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,d⟩
  change i = j at same
  subst j
  cases b <;> cases d <;> simp [flip]

private theorem flip_ne (p : End a) : flip p ≠ p := by cases p with | mk i b => cases b <;> simp [flip]

/-- A fragment stores its internal physical walk. A continuation crosses
exactly the listed original edge between the two gates. Private terminal
arms are included in their fragment's walk. -/
structure Diagram (G : Network n m) (a : ℕ) where
  gate : End a → Fin G.nV
  inside (i : Fin a) : Walk G (gate (i,false)) (gate (i,true))
  seam : End a → Option (Fin G.nE × End a)
  crosses p e q : seam p = some (e,q) → G.Joins e (gate p) (gate q)
  symmetric p e q : seam p = some (e,q) → seam q = some (e,p)
  separate p e q : seam p = some (e,q) → p ≠ q

variable (D : Diagram G a)

def Diagram.oriented (p : End a) : Walk G (D.gate p) (D.gate (flip p)) := by
  rcases p with ⟨i,b⟩
  cases b with
  | false => exact D.inside i
  | true => exact (D.inside i).reverse

/-- A typed itinerary contains only actual occupied seams. The final
endpoint is free, and the traversed fragment and seam edges are retained. -/
inductive Chain : End a → End a → Type
  | last (p : End a) (free : D.seam (flip p) = none) : Chain p (flip p)
  | next {p q t : End a} (e : Fin G.nE) (paired : D.seam (flip p) = some (e,q))
      (tail : Chain q t) : Chain p t

namespace Chain
variable {D}

def atoms {p t : End a} : Chain D p t → List (Fin a)
  | .last p _ => [p.1]
  | .next (p := p) _ _ tail => p.1 :: tail.atoms

def walk {p t : End a} : Chain D p t → Walk G (D.gate p) (D.gate t)
  | .last p _ => D.oriented p
  | .next (p := p) e paired tail =>
    (D.oriented p).append (.cons e (D.crosses _ _ _ paired) tail.walk)

theorem free_end {p t : End a} (c : Chain D p t) : D.seam t = none := by
  induction c with
  | last _ h => exact h
  | next _ _ _ ih => exact ih

end Chain

private def Frontier (left : Finset (Fin a)) (p : End a) :=
  ∀ r e q, r.1 ∉ left → D.seam r = some (e,q) → q.1 ∈ left → q = p

private def Back (left : Finset (Fin a)) (p : End a) :=
  ∀ e q, D.seam p = some (e,q) → q.1 ∉ left

/-- At a frontier every previously used atom leads back into the used
set, except for the seam which enters the current atom. -/
private theorem advance (left : Finset (Fin a)) {p q : End a} (entry : p.1 ∈ left)
    (front : Frontier D left p) (back : Back D left p)
    {e} (pair : D.seam (flip p) = some (e,q)) :
    q.1 ∈ left.erase p.1 ∧ Frontier D (left.erase p.1) q ∧ Back D (left.erase p.1) q := by
  have rev := D.symmetric _ _ _ pair
  have fresh : q.1 ∈ left := by
    by_contra old
    exact flip_ne p (front q e (flip p) old rev entry)
  have other : q.1 ≠ p.1 := by
    intro same
    rcases same_atom p q same.symm with eq | eq
    · rw [eq] at rev
      exact back e (flip p) rev entry
    · exact D.separate _ _ _ pair eq.symm
  refine ⟨Finset.mem_erase.mpr ⟨other,fresh⟩,?_,?_⟩
  · intro r f u absent h still
    obtain ⟨different,available⟩ := Finset.mem_erase.mp still
    by_cases used : r.1 ∈ left
    · have eq : r.1 = p.1 := by
        by_contra off
        exact absent (Finset.mem_erase.mpr ⟨off,used⟩)
      rcases same_atom p r eq.symm with same | same
      · subst r
        exact (back f u h available).elim
      · rw [same,pair] at h
        exact (congrArg Prod.snd (Option.some.inj h)).symm
    · have eq := front r f u used h available
      exact (different (congrArg Prod.fst eq)).elim
  · intro f u h
    rw [rev] at h
    have eq : flip p = u := congrArg Prod.snd (Option.some.inj h)
    rw [← eq]
    exact Finset.not_mem_erase _ _

private structure Result (left : Finset (Fin a)) (p : End a) where
  finish : End a
  path : Chain D p finish
  distinct : path.atoms.Nodup
  used : ∀ i ∈ path.atoms, i ∈ left

private def follow (left : Finset (Fin a)) (p : End a) (entry : p.1 ∈ left)
    (front : Frontier D left p) (back : Back D left p) : Result D left p :=
  match h : D.seam (flip p) with
  | none => ⟨flip p,.last p h,by simp [Chain.atoms],by simpa [Chain.atoms] using entry⟩
  | some (e,q) =>
    let step := advance D left entry front back h
    let tail := follow (left.erase p.1) q step.1 step.2.1 step.2.2
    ⟨tail.finish,.next e h tail.path,
      List.nodup_cons.mpr ⟨fun seen => Finset.not_mem_erase _ _ (tail.used _ seen),tail.distinct⟩,
      fun i hi => (List.mem_cons.mp hi).elim (fun eq => eq ▸ entry)
        (fun mem => Finset.mem_of_mem_erase (tail.used i mem))⟩
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem entry

/-- Start at any unpaired endpoint. The resulting terminal chain never
uses a local atom twice, even when other components contain cycles. -/
def trace (p : End a) (free : D.seam p = none) :
    (t : End a) × {c : Chain D p t // c.atoms.Nodup ∧ c.atoms.length ≤ a} := by
  let result := follow D Finset.univ p (Finset.mem_univ _)
    (fun r _ _ h => (h (Finset.mem_univ r.1)).elim)
    (fun _ _ h => by rw [free] at h; contradiction)
  have bound := result.distinct.length_le_card
  exact ⟨result.finish,result.path,result.distinct,by simpa using bound⟩

/-- Read a simple original route when the open ends are different
terminals and the physical walk has ordinary interiors. The return value
carries a proof that all retained steps were taken by this traversal. -/
def Chain.route {p t : End a} (c : Chain D p t) (s d : Terminal n m)
    (source : D.gate p = G.terminal s) (dest : D.gate t = G.terminal d) (ne : s ≠ d)
    (proper : ∀ v ∈ (c.walk.steps.map Prod.snd).dropLast, ∀ z, v ≠ G.terminal z) :
    {r : Route G // r.src = s ∧ r.dst = d ∧ r.steps.Sublist c.walk.steps} :=
  eraseRoute ne c.walk.steps (source ▸ dest ▸ c.walk.validSteps) proper

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
