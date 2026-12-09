import Multiflow.Algorithm.Recursion.DoubleCliqueMixedBoundaryShare

/-! Compaction preserves each live physical cut slot exactly once.
The realized nonempty flags therefore select precisely the terminal bins. -/
namespace Multiflow.DoubleClique.Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}
namespace LiveCore.View

theorem projectCut_nodup (T : View G c) (xs : List (Fin G.nE)) : (T.projectCut xs).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange _)

theorem projectCut_exact (T : View G c) (xs : List (Fin G.nE)) (unique : xs.Nodup) (live : ∀e∈xs,0<c e) :
    (T.projectCut xs).length=xs.length := by
  have same : (T.projectCut xs).toFinset.map T.edge=xs.toFinset := by
    ext e
    constructor
    · intro h
      obtain ⟨j,mem,rfl⟩ := Finset.mem_map.mp h
      exact List.mem_toFinset.mpr ((T.projectCut_mem xs j).mp (List.mem_toFinset.mp mem))
    · intro h
      have hit := List.mem_toFinset.mp h
      obtain ⟨j,rfl⟩ := T.cover e (live e hit)
      exact Finset.mem_map.mpr ⟨j,List.mem_toFinset.mpr ((T.projectCut_mem xs j).mpr hit),rfl⟩
  simpa only [Finset.card_map,List.toFinset_card_of_nodup (T.projectCut_nodup xs),List.toFinset_card_of_nodup unique]
    using congrArg Finset.card same
end LiveCore.View
namespace MixedTreeCredit
open BridgeMassOrder OrdinaryBins

theorem projected_nonempty (B : Bins G c) (xs : List (Fin G.nE)) (live : ∀e∈xs,0<c e) (q : Fin G.nV) :
    let T := (LiveCore.prepare G (B.mask q)).value
    (!(T.projectCut (xs.filter fun e => B.owner e=q)).isEmpty)=decide (q∈terminalBins B xs) := by
  let T := (LiveCore.prepare G (B.mask q)).value
  let cut := xs.filter fun e => decide (B.owner e=q)
  apply Bool.eq_iff_iff.mpr
  change (!((T.projectCut cut).isEmpty))=true ↔ decide (q∈terminalBins B xs)=true
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨member,owner⟩ := List.mem_filter.mp ((T.projectCut_mem cut j).mp h)
    exact Finset.mem_image.mpr ⟨T.edge j,List.mem_toFinset.mpr member,of_decide_eq_true owner⟩
  · intro h
    obtain ⟨e,mem,own⟩ := Finset.mem_image.mp h
    have old := List.mem_toFinset.mp mem
    have pos : 0<B.mask q e := by simpa only [Bins.mask,if_pos own] using live e old
    obtain ⟨j,rfl⟩ := T.cover e pos
    exact ⟨j,(T.projectCut_mem cut j).mpr (List.mem_filter.mpr ⟨old,decide_eq_true own⟩)⟩

theorem projected_scores (B : Bins G c) (xs : List (Fin G.nE)) (live : ∀e∈xs,0<c e) :
    ((B.ids.filter fun q => let T := (LiveCore.prepare G (B.mask q)).value
      !(T.projectCut (xs.filter fun e => B.owner e=q)).isEmpty).map fun q =>
      let T := (LiveCore.prepare G (B.mask q)).value; score T.graph T.capacity).sum=binScore B (terminalBins B xs) := by
  simp only [projected_nonempty B xs live,compact_score]
  let paid := B.ids.filter fun q => decide (q∈terminalBins B xs)
  have nd : paid.Nodup := B.distinct.filter _
  have selected : paid.toFinset=terminalBins B xs := by
    ext q
    have sub := terminalBins_subset B xs live
    simp only [paid,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  change (paid.map fun q => score G (B.mask q)).sum=_
  rw [←List.sum_toFinset _ nd,selected]
  rfl
end MixedTreeCredit
end Multiflow.DoubleClique.Island
