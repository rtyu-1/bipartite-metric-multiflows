import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteQuery

/-! Price only red roots that can occur at the given physical vertex. -/
namespace Multiflow.DoubleClique.Island.FrozenSiteQuery
open PositiveSweepWork
open Multiflow.AlgorithmArithmeticSparse (Work)
open private scan missed probe probe_work from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteQuery
variable {n m : ℕ} {G : Network n m}

def among (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (as : List (Fin n)) (cover : ∀ f∈minimizers G c, ∀ a b,f.val v=.midpoint a b → a∈as)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) : Work (Result c v) :=
  let found := scan hn hm c v as
  match hit : found.value with
  | some r => ⟨.midpoint r.val.1 r.val.2 r.property,found.ops⟩
  | none => ⟨.center (by
      intro f mf
      cases site : f.val v with
      | center => rfl
      | left i => have k := core f mf; rw [site] at k; cases k
      | right i => have k := core f mf; rw [site] at k; cases k
      | midpoint a b => exact False.elim (missed hn hm c v core _ hit a (cover f mf a b site) f mf b site)),found.ops⟩

theorem among_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (v : Fin G.nV) (as : List (Fin n))
    (cover : ∀ f∈minimizers G c, ∀ a b,f.val v=.midpoint a b → a∈as)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) :
    (among hn hm c v as cover core).ops ≤ as.length*(allowance (2+G.nV+G.nE)+1) := by
  let cost := allowance (2+G.nV+G.nE)+1
  have bounds (as : List (Fin n)) : (scan hn hm c v as).ops≤as.length*cost := by
    induction as with
    | nil => simp [scan]
    | cons a as ih =>
      have one := probe_work hn hm c unit v a
      simp only [scan,List.length_cons]
      rw [Nat.succ_mul]
      split
      · exact (show (probe hn hm c v a).ops≤cost from one).trans (by omega)
      · exact (Nat.add_le_add one ih).trans_eq (Nat.add_comm ..)
  have result := bounds as
  unfold among
  dsimp only
  split <;> exact result

end Multiflow.DoubleClique.Island.FrozenSiteQuery
