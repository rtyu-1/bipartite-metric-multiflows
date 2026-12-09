import Multiflow.Existence.Reductions.DoubleCliqueNormalizedObstruction

/-! Remove zero-capacity edges even after selecting the lexicographic
minimum. Strict slack tests on physical interior edges can therefore use
strictly positive capacities. -/
namespace Multiflow.DoubleClique.Island

variable {n m k : ℕ}

theorem pruned_ordinaryMass (G : Network n m) (c : Fin G.nE → ℕ) :
    ordinaryMass (PrunedEdges.net G c) (PrunedEdges.cap G c) = ordinaryMass G c := by
  classical
  let amount (e : Fin G.nE) := if IsOrdinaryEdge G e then c e else 0
  change (∑ j : Fin (PrunedEdges.net G c).nE, amount (PrunedEdges.original G c j)) = ∑ e, amount e
  apply (((Fintype.equivFin (PrunedEdges.Active G c)).sum_comp
    (fun j => amount (PrunedEdges.original G c j))).symm).trans
  simp only [PrunedEdges.original,Equiv.symm_apply_apply]
  have dead (a : {e : Fin G.nE // ¬ 0 < c e}) : amount a.val = 0 := by
    simp [amount,Nat.eq_zero_of_not_pos a.property]
  simpa only [dead,Finset.sum_const_zero,add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun e => 0 < c e) amount

theorem NormalizedObstruction.pruned_one (B : NormalizedObstruction n m k)
    (e : Fin (PrunedEdges.net B.G B.c).nE) : PrunedEdges.cap B.G B.c e = 1 := by
  have hp := PrunedEdges.original_pos B.G B.c e
  have hu := B.normal.1 (PrunedEdges.original B.G B.c e)
  change B.c (PrunedEdges.original B.G B.c e) = 1
  omega

/-- Drop all zero records, retaining the obstruction and its complete
lexicographic induction hypothesis. -/
noncomputable def NormalizedObstruction.pruned (B : NormalizedObstruction n m k) :
    NormalizedObstruction n m k where
  G := PrunedEdges.net B.G B.c
  c := PrunedEdges.cap B.G B.c
  normal := ⟨fun e => (B.pruned_one e).le,fun v hv =>
    (PrunedEdges.degree_eq B.G B.c v).trans (B.normal.2 v hv)⟩
  bad := fun h => B.bad (PrunedEdges.gridOpt_project B.G B.c h)
  smaller J w hn less := B.smaller J w hn (by simpa only [pruned_ordinaryMass] using less)

theorem positive_obstruction_of_failure (fail : ¬ EulerBound n m k) :
    ∃ B : NormalizedObstruction n m k, ∀ e, B.c e = 1 := by
  obtain ⟨B⟩ := normalized_obstruction_of_failure fail
  exact ⟨B.pruned,B.pruned_one⟩

end Multiflow.DoubleClique.Island
