import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionFork
import Multiflow.Existence.Splitting.DoubleCliqueLoopReduction

/-! Independent full reduction for two arms ending at the same neighbor. -/
namespace Multiflow.DoubleClique.Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- Two different live edge records join the same two sites. -/
def ParallelAt (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : Prop :=
  ∃ (a b : Fin G.nE) (u : Fin G.nV), a ≠ b ∧ 0 < c a ∧ 0 < c b ∧
    G.Joins a v u ∧ G.Joins b v u

namespace FourFork
private def reorder (D : FourFork G c v) (p : Equiv.Perm (Fin 2 × Bool)) : FourFork G c v where
  ordinary := D.ordinary
  arm := p.toEmbedding.trans D.arm
  neighbor i := D.neighbor (p i)
  live i := D.live (p i)
  away i := D.away (p i)
  joined i := D.joined (p i)
  cover e pos inc := by
    obtain ⟨i,eq⟩ := D.cover e pos inc
    exact ⟨p.symm i,by simpa using eq⟩

private theorem incident {e : Fin G.nE} {u} (h : G.Joins e v u) :
    (G.edge e).1 = v ∨ (G.edge e).2 = v := by rcases h with l|r <;> simp [*]

private theorem neighbor_unique {e : Fin G.nE} {u w} (h : G.Joins e v u)
    (k : G.Joins e v w) : u = w := by
  rcases h with h|h <;> rcases k with k|k <;> rw [h] at k
  · exact congrArg Prod.snd k
  · exact (congrArg Prod.snd k).trans (congrArg Prod.fst k)
  · exact (congrArg Prod.fst k).trans (congrArg Prod.snd k)
  · exact congrArg Prod.fst k

theorem exists_common_neighbor (normal : UnitFour G c) (ordinary : ∀ t, v ≠ G.terminal t)
    (loopless : ∀ e, 0 < c e → G.edge e ≠ (v,v)) (pair : ParallelAt G c v) :
    ∃ (D : FourFork G c v) (u : Fin G.nV), u ≠ v ∧ ∀ i, D.neighbor (i,false) = u := by
  obtain ⟨a,b,u,ne,ha,hb,ja,jb⟩ := pair
  obtain ⟨D,d₀,d₁⟩ := fourFork_starting_at normal ordinary loopless a b ne ha hb (incident ja) (incident jb)
  have h₀ := D.joined (0,false)
  have h₁ := D.joined (0,true)
  rw [d₀] at h₀
  rw [d₁] at h₁
  have u₀ := neighbor_unique h₀ ja
  have u₁ := neighbor_unique h₁ jb
  let σ : Equiv.Perm (Fin 2 × Bool) := Equiv.swap (0,true) (1,false)
  have e₀ : σ (0,false) = (0,false) := by decide
  have e₁ : σ (1,false) = (0,true) := by decide
  refine ⟨D.reorder σ,u,by simpa [← u₀] using D.away (0,false),?_⟩
  intro i
  fin_cases i
  · exact (congrArg D.neighbor e₀).trans u₀
  · exact (congrArg D.neighbor e₁).trans u₁

/-- Assign the common neighbor's label to the removed ordinary vertex.
This preserves every child potential's objective, so the selected real
child optimum reaches the parent minimum price. -/
theorem parallel_lossless (dual : ∀ H : Network n m, PinnedDuality H)
    (normal : UnitFour G c) (ordinary : ∀ t, v ≠ G.terminal t)
    (loopless : ∀ e, 0 < c e → G.edge e ≠ (v,v)) (pair : ParallelAt G c v)
    (f : Pinned G) (minimal : f ∈ minimizers G c) :
    ∃ D : FourFork G c v, ∃ S : Stock D.network, Feasible D.network D.capacity S ∧
      pinnedCost c f ≤ value S := by
  obtain ⟨D,u,away,same⟩ := exists_common_neighbor normal ordinary loopless pair
  obtain ⟨S,g,nn,cap,tight⟩ := dual D.network (fun e => (D.capacity e : ℝ))
    (fun e => Nat.cast_nonneg _)
  change value S = pinnedCost D.capacity g at tight
  obtain ⟨h,eq⟩ := D.asRows.lossless_at g ⟨u,away⟩ same
  exact ⟨D,S,⟨nn,cap⟩,((mem_minimizers c f).1 minimal h).trans_eq (eq.trans tight.symm)⟩

end FourFork

/-- Parallel neighbors cannot occur at a loopless ordinary vertex of a
lexicographically minimal obstruction, regardless of its dual labels. -/
theorem no_parallel_at_minimal {k : ℕ} (B : NormalizedObstruction n m k) (hk : 0 < k)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (v : Fin B.G.nV) (ordinary : ∀ t, v ≠ B.G.terminal t)
    (loopless : ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v)) : ¬ ParallelAt B.G B.c v := by
  intro pair
  obtain ⟨D,u,away,same⟩ := FourFork.exists_common_neighbor B.normal ordinary loopless pair
  obtain ⟨S,g,nn,cap,tight⟩ := dual D.network (fun e => (D.capacity e : ℝ))
    (fun e => Nat.cast_nonneg _)
  change value S = pinnedCost D.capacity g at tight
  obtain ⟨h,eq⟩ := D.asRows.lossless_at g ⟨u,away⟩ same
  apply B.bad
  apply D.lift_grid hk _ (pinned_admissible h.val h.property) S ⟨nn,cap⟩ (eq.trans tight.symm).le
  apply B.smaller _ _ (D.unitFour B.normal)
  exact (lt_or_eq_of_le D.ordinaryMass_le).imp id (fun e => ⟨e,D.fewer_vertices⟩)

/-- The independent local reductions leave only a loopless site with
four distinct neighbors for the real natural-fork theorem. -/
theorem naturalForkLossless_of_distinct (dual : ∀ H : Network n m, PinnedDuality H)
    (normal : UnitFour G c)
    (loopless : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ e, 0 < c e → G.edge e ≠ (v,v))
    (single : ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) →
      (∀ e, 0 < c e → G.edge e ≠ (v,v)) → ¬ ParallelAt G c v →
      (∃ t, f.val v = natural t) → SingleSplittableFork G c v) : NaturalForkLossless G c := by
  intro f minimal v ordinary lab
  have noLoop := loopless v ordinary
  by_cases pair : ParallelAt G c v
  · exact FourFork.parallel_lossless dual normal ordinary noLoop pair f minimal
  · exact naturalFork_of_single dual f minimal (single f minimal v ordinary noLoop pair lab)

theorem NormalizedObstruction.core_of_distinct_natural_forks {k : ℕ}
    (B : NormalizedObstruction n m k) (hk : 0 < k) (t : Terminal n m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (single : ∀ f ∈ minimizers B.G B.c, ∀ v, (∀ s, v ≠ B.G.terminal s) →
      (∀ e, 0 < B.c e → B.G.edge e ≠ (v,v)) → ¬ ParallelAt B.G B.c v →
      (∃ s, f.val v = natural s) → SingleSplittableFork B.G B.c v) :
    ∀ f ∈ minimizers B.G B.c, ∀ v, (∀ s, v ≠ B.G.terminal s) → CoreSite (f.val v) := by
  apply core_of_minimal_natural_forks hk B.normal B.bad _ B.smaller
  exact naturalForkLossless_of_distinct dual B.normal
    (LoopReduction.no_positive_loop B hk dual t) single

end Multiflow.DoubleClique.Island
