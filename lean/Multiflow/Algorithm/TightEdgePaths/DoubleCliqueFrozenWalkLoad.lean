import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkFamily

/-! Distinct open chains emitted in the chosen direction have no fragment in
common. Count an internal fragment twice and charge one copy of each seam
to each of its two ends. This pays exactly twice the traversed edge cost
on an open chain, for any nonnegative integral price on the physical edges. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open Sewing
open private same_atom from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalk
open private flip_flip Chain.same_finish from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkFamily
variable {n m a : ℕ} {G : Network n m} {D : Diagram G a}

/-- If an atom is visited, its two sides lead back to the two ends of
the same chain. The second path is accumulated while traversing the prefix. -/
private theorem Chain.split_at_atom {p t s : End a} (c : Chain D p t)
    (back : Chain D (flip p) s) {i : Fin a} (mem : i ∈ c.atoms) :
    ∃ r : End a, r.1 = i ∧ Nonempty (Chain D r t) ∧ Nonempty (Chain D (flip r) s) := by
  induction c generalizing s with
  | last p free =>
    have same : i = p.1 := by simpa [Chain.atoms] using mem
    exact ⟨p,same.symm,⟨.last p free⟩,⟨back⟩⟩
  | @next p q t e pair tail ih =>
    rcases List.mem_cons.mp mem with atHead | inTail
    · exact ⟨p,atHead.symm,⟨.next e pair tail⟩,⟨back⟩⟩
    · exact ih (.next (p := flip q) e (by simpa only [flip_flip] using D.symmetric _ _ _ pair) back) inTail

private theorem Chain.open_split {p t : End a} (c : Chain D p t)
    (free : D.seam p = none) {i : Fin a} (mem : i ∈ c.atoms) :
    ∃ r : End a, r.1 = i ∧ Nonempty (Chain D r t) ∧ Nonempty (Chain D (flip r) p) := by
  have back : Chain D (flip p) p := by
    simpa only [flip_flip] using Chain.last (D := D) (flip p) (by simpa only [flip_flip] using free)
  exact c.split_at_atom back mem

theorem Chain.ends_of_shared {p t q u : End a} (c : Chain D p t) (d : Chain D q u)
    (fp : D.seam p = none) (fq : D.seam q = none) {i : Fin a}
    (ci : i ∈ c.atoms) (di : i ∈ d.atoms) :
    (p = q ∧ t = u) ∨ (p = u ∧ t = q) := by
  obtain ⟨r,hr,⟨rt⟩,⟨rp⟩⟩ := c.open_split fp ci
  obtain ⟨v,hv,⟨vu⟩,⟨vq⟩⟩ := d.open_split fq di
  rcases same_atom r v (hr.trans hv.symm) with h | h
  · subst v
    exact Or.inl ⟨Chain.same_finish rp vq,Chain.same_finish rt vu⟩
  · subst v
    rw [flip_flip] at vq
    exact Or.inr ⟨Chain.same_finish rp vu,Chain.same_finish rt vq⟩

abbrev Start (D : Diagram G a) :=
  {p : {q : End a // D.seam q = none} // number p.val < number (partner D p).val}

def Start.chain (p : Start D) : Chain D p.val.val (partner D p.val).val :=
  (trace D p.val.val p.val.property).2.val

theorem Start.eq_of_shared (p q : Start D) {i : Fin a}
    (hp : i ∈ p.chain.atoms) (hq : i ∈ q.chain.atoms) : p = q := by
  rcases p.chain.ends_of_shared q.chain p.val.property q.val.property hp hq with same | swapped
  · exact Subtype.ext (Subtype.ext same.1)
  · have h := p.property
    have k := q.property
    rw [swapped.1,swapped.2] at h
    omega

/-- All chosen starts can be charged for their atoms at most once in total.
Components with no free end use none of this upper bound. -/
theorem Start.charges_le (S : Finset (Start D)) (cost : Fin a → ℕ) :
    ∑ p ∈ S, ∑ i ∈ p.chain.atoms.toFinset, cost i ≤ ∑ i, cost i := by
  classical
  have disj (p : Start D) (_ : p ∈ S) (q : Start D) (_ : q ∈ S) (ne : p ≠ q) :
      Disjoint p.chain.atoms.toFinset q.chain.atoms.toFinset := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ne (p.eq_of_shared q (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  rw [← Finset.sum_biUnion disj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

namespace Diagram
variable (D) (price : Fin G.nE → ℕ)

def seamCost (p : End a) : ℕ :=
  match D.seam p with
  | none => 0
  | some (e,_) => price e

def fragmentCost (i : Fin a) : ℕ :=
  2 * (D.inside i).price price + D.seamCost price (i,false) + D.seamCost price (i,true)

private theorem endpoints_cost (p : End a) :
    D.fragmentCost price p.1 = 2 * (D.oriented p).price price +
      D.seamCost price p + D.seamCost price (flip p) := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [fragmentCost,oriented,flip,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

end Diagram

theorem Chain.cost_balance {p t : End a} (c : Chain D p t) (price : Fin G.nE → ℕ) :
    2*c.walk.price price + D.seamCost price p + D.seamCost price t =
      (c.atoms.map (D.fragmentCost price)).sum := by
  induction c with
  | last p _ => simp [Chain.walk,Chain.atoms,D.endpoints_cost price p]
  | @next p q t e pair tail ih =>
    have out : D.seamCost price (flip p) = price e := by simp [Diagram.seamCost,pair]
    have enter : D.seamCost price q = price e := by simp [Diagram.seamCost,D.symmetric _ _ _ pair]
    simp only [Chain.walk,Walk.price_append,Walk.price,Chain.atoms,List.map_cons,List.sum_cons]
    rw [D.endpoints_cost price p]
    omega

theorem Start.walk_cost (p : Start D) (price : Fin G.nE → ℕ) :
    2*p.chain.walk.price price = ∑ i ∈ p.chain.atoms.toFinset, D.fragmentCost price i := by
  classical
  have distinct := (trace D p.val.val p.val.property).2.property.1
  have eq := p.chain.cost_balance price
  simp only [Diagram.seamCost,p.val.property,(partner D p.val).property,Nat.add_zero] at eq
  rw [eq]
  exact (List.sum_toFinset _ (by exact distinct)).symm

theorem Start.total_walk_cost (S : Finset (Start D)) (price : Fin G.nE → ℕ) :
    ∑ p ∈ S, 2*p.chain.walk.price price ≤ ∑ i, D.fragmentCost price i := by
  simp only [Start.walk_cost]
  exact Start.charges_le S _

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
