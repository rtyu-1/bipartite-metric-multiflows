import Multiflow.Existence.Splitting.DoubleCliqueLoopArms
import Multiflow.Existence.Reductions.DoubleCliqueNormalizedObstruction

/-! Suppression of an ordinary vertex carrying positive loops. After discarding
the loops the surviving zero or two arms form at most one chord. Assigning the
deleted vertex the label at one end of that chord preserves the child dual cost. -/
namespace Multiflow.DoubleClique.Island
noncomputable section

variable {n m r k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def costTwice (G : Network n m) (c : Fin G.nE → ℕ) (f : Pinned G) : ℕ :=
  ∑ e, c e * siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)

private theorem twice_eq (f : Pinned G) : (costTwice G c f : ℝ) = 2 * pinnedCost c f := by
  unfold costTwice pinnedCost dualCost lengthOf
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

namespace ForkRows
variable (D : ForkRows r G c v)

private def extend (g : Pinned D.network) (a : Site n m) : Pinned G := by
  let f (x : Fin G.nV) := if h : x ≠ v then g.val (Fintype.equivFin (Survivor v) ⟨x,h⟩) else a
  exact ⟨f,fun t => by simpa [f,(D.ordinary t).symm,network] using g.property t⟩

private def label (g : Pinned D.network) (i : Fin r × Bool) : Site n m :=
  g.val (Fintype.equivFin (Survivor v) ⟨D.neighbor i,D.away i⟩)

private theorem exact_extend (g : Pinned D.network) (a : Site n m)
    (same : ∀ i, D.label g (i,false) = a) :
    pinnedCost c (D.extend g a) = pinnedCost D.capacity g := by
  have eq : costTwice G c (D.extend g a) = costTwice D.network D.capacity g := by
    let f := D.extend g a
    let q (e : Fin G.nE) := siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)
    change (∑ e, c e * q e) = _
    rw [← D.sum_partition q]
    unfold costTwice
    change _ = ∑ j : Fin (G.nE + r), D.capacity j *
      siteDist (g.val (D.network.edge j).1) (g.val (D.network.edge j).2)
    rw [Fin.sum_univ_add]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro e _
      by_cases h : kept (v := v) e
      · simp [q,f,extend,network,capacity,leg,oldLeg,h,h.1,h.2]
      · simp [capacity,h]
    · have spoke (i) : q (D.arm i) = siteDist a (D.label g i) := by
        rcases D.joined i with h|h
        · simp [q,f,extend,h,D.away,label]
        · simpa [q,f,extend,h,D.away,label] using siteDist_symm (D.label g i) a
      simp_rw [spoke]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      rw [same i]
      simp [network,capacity,leg,chord,← same i,label,siteDist_eq_zero]
  have realEq := congrArg (fun z : ℕ => (z:ℝ)) eq
  dsimp only at realEq
  rw [twice_eq,twice_eq] at realEq
  linarith

/-- A common physical endpoint of the chosen pairs gives a cost-preserving
extension at the deleted vertex, for any number of pairs. -/
theorem lossless_at (g : Pinned D.network) (z : Survivor v) (same : ∀ i, D.neighbor (i,false) = z.val) :
    ∃ f : Pinned G, pinnedCost c f = pinnedCost D.capacity g := by
  refine ⟨_,D.exact_extend g (g.val (Fintype.equivFin _ z)) ?_⟩
  intro i
  unfold label
  apply congrArg g.val
  apply congrArg (Fintype.equivFin (Survivor v))
  exact Subtype.ext (same i)

theorem lossless_extension (g : Pinned D.network) (small : r ≤ 1) (t : Terminal n m) :
    ∃ f : Pinned G, pinnedCost c f = pinnedCost D.capacity g := by
  by_cases hn : 0 < r
  · let i : Fin r := ⟨0,hn⟩
    exact ⟨_,D.exact_extend g (D.label g (i,false)) (fun j => by
      rw [show j = i from Fin.ext (by have := j.isLt; dsimp [i]; omega)])⟩
  · exact ⟨_,D.exact_extend g (natural t) (fun j => by have := j.isLt; omega)⟩

end ForkRows

namespace LoopReduction

private theorem pinned_effective (f : Pinned G) :
    pinnedCost (effective c v) f = pinnedCost c f := by
  unfold pinnedCost dualCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.edge e = (v,v)
  · simp [effective,lengthOf,h,siteDist_eq_zero]
  · simp [effective,h]

/-- A positive loop at an ordinary vertex cannot occur in a lexicographically
minimal obstruction. This includes a vertex supported entirely by loops and
two live parallel arms ending at the same neighbor. -/
theorem no_positive_loop (B : NormalizedObstruction n m k) (hk : 0 < k)
    (dual : ∀ H : Network n m, PinnedDuality H) (t : Terminal n m)
    (v : Fin B.G.nV) (ord : ∀ s, v ≠ B.G.terminal s) (e : Fin B.G.nE)
    (pos : 0 < B.c e) : B.G.edge e ≠ (v,v) := by
  intro loop
  obtain ⟨r,small,⟨D⟩⟩ := rows_of_loop B.c v B.normal ord t ⟨e,pos,loop⟩
  have norm := D.unitFour (fun j => (effective_le B.c v j).trans (B.normal.1 j))
    (fun u ne uord => (degree_other B.c v ne).trans (B.normal.2 u uord))
  have child : GridOpt D.network D.capacity k :=
    B.smaller _ _ norm ((lt_or_eq_of_le (D.ordinaryMass_le.trans (mass_le B.c v))).imp
      id (fun eq => ⟨eq,D.fewer_vertices⟩))
  obtain ⟨S,opt,grid⟩ := child
  obtain ⟨F,g,nn,cap,attains⟩ := dual D.network (fun e => (D.capacity e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value F = pinnedCost D.capacity g at attains
  obtain ⟨f,eq⟩ := D.lossless_extension g small t
  apply B.bad
  apply D.expansion.gridOpt hk B.c D.capacity (fun j => (D.capacity_account j).trans
    (effective_le B.c v j)) S opt.1 grid _ (pinned_admissible f.val f.property)
  change pinnedCost B.c f ≤ _
  rw [← pinned_effective (v := v),eq]
  apply le_trans _ (opt.2 F ⟨nn,cap⟩)
  exact attains.ge

end LoopReduction
end
end Multiflow.DoubleClique.Island

