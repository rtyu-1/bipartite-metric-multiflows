import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
import Multiflow.Existence.Reassembly.DoubleCliqueComponentBoundary

/-! A physical edge can leave at most two distinct ordinary islands.
Count the actual filtered lists used to generate per-island candidates. -/
namespace Multiflow.DoubleClique.Island.Frozen.PortBudget
open CutParity
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

def edges (G : Network n m) (S : Finset (Fin G.nV)) : List (Fin G.nE) :=
  (List.finRange G.nE).filter fun e => decide (((G.edge e).1∈S) ≠ ((G.edge e).2∈S))

theorem mem_edges (S : Finset (Fin G.nV)) (e : Fin G.nE) :
    e∈edges G S ↔ ((G.edge e).1∈S) ≠ ((G.edge e).2∈S) := by simp [edges]

private theorem count (S : Finset (Fin G.nV)) :
    (edges G S).length = ∑ e : Fin G.nE, if e∈edges G S then 1 else 0 := by
  rw [Finset.sum_boole]
  have distinct : (edges G S).Nodup := (List.nodup_finRange G.nE).filter _
  simp only [Nat.cast_id]
  rw [←List.toFinset_card_of_nodup distinct]
  apply congrArg Finset.card
  ext e
  simp [edges]

private theorem once (I : FrozenComponentIndex.Index G c) (v : Fin G.nV) :
    (∑ i : Fin I.ids.length, if v ∈ (I.equiv i).val then (1:ℕ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id,Finset.card_le_one_iff]
  intro i j hi hj
  apply I.equiv.injective
  apply Subtype.ext
  have key (U : Component G c) (h : v∈U.val) : zeroComponent G c v = U.val := by
    obtain ⟨u,_,eq⟩ := U.property
    rw [eq] at h ⊢
    exact zeroComponent_eq_of_mem h
  exact (key _ (Finset.mem_filter.mp hi).2).symm.trans (key _ (Finset.mem_filter.mp hj).2)

theorem total_edges (I : FrozenComponentIndex.Index G c) :
    (∑ i : Fin I.ids.length, (edges G (I.equiv i).val).length) ≤ 2*G.nE := by
  simp_rw [count]
  rw [Finset.sum_comm]
  have per (e : Fin G.nE) : (∑ i : Fin I.ids.length, if e∈edges G (I.equiv i).val then 1 else 0) ≤ 2 := by
    have charge (i : Fin I.ids.length) :
        (if e∈edges G (I.equiv i).val then 1 else 0) ≤
          (if (G.edge e).1∈(I.equiv i).val then 1 else 0)+(if (G.edge e).2∈(I.equiv i).val then 1 else 0) := by
      by_cases a : (G.edge e).1∈(I.equiv i).val <;> by_cases b : (G.edge e).2∈(I.equiv i).val <;> simp [mem_edges,a,b]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charge i)
    rw [Finset.sum_add_distrib] at h
    exact h.trans (Nat.add_le_add (once I _) (once I _))
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => per e)

end Multiflow.DoubleClique.Island.Frozen.PortBudget
