import Multiflow.Center.Matchings.DoubleCliqueCenterLeafPartition

/-! The ordinary core of a minimal unique-center obstruction has physical
degree two or three at every vertex. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ}

private theorem two_ordinary_neighbors_of_minimality (B : UniqueCenterFailure n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    ∃ i j, i ≠ j ∧ CutParity.Ordinary B.G (D.neighbor i) ∧ CutParity.Ordinary B.G (D.neighbor j) := by
  classical
  obtain ⟨i,oi⟩ := B.ordinary_neighbor D dual
  by_contra bad
  let last : FourPorts := (1,true)
  let σ := Equiv.swap last i
  let P := D.permuted σ
  have sw : σ last=i := Equiv.swap_apply_left _ _
  have here : CutParity.Ordinary B.G (P.neighbor last) := by
    change CutParity.Ordinary B.G (D.neighbor (σ last))
    simpa only [sw] using oi
  have root (k : FourPorts) (ne : k ≠ last) : ∃ t, P.neighbor k = B.G.terminal t := by
    by_contra! no
    apply bad
    refine ⟨σ k,i,(fun eq => ne (σ.injective (eq.trans sw.symm))),no,oi⟩
  obtain ⟨s,hs⟩ := root (0,false) (by decide)
  obtain ⟨t,ht⟩ := root (0,true) (by decide)
  obtain ⟨u,hu⟩ := root (1,false) (by decide)
  exact B.no_three_arm_leaf P dual red blue s t u hs ht hu here

variable {centerOrigin : CenterOrigin} (B : CenterCase n m centerOrigin)

theorem CenterCase.two_ordinary_neighbors
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    ∃ i j, i ≠ j ∧ CutParity.Ordinary B.G (D.neighbor i) ∧ CutParity.Ordinary B.G (D.neighbor j) := by
  cases centerOrigin with
  | minimal => exact two_ordinary_neighbors_of_minimality B D dual red blue
  | scanned => exact B.twoOrdinary v D

/-- The lower and upper bounds count incident edge records, including
their multiplicities in the supply graph. -/
theorem CenterCase.ordinary_degree_bounds
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (t : Terminal n m) (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v) :
    2 ≤ (ordinaryEdgesAt B.G v).card ∧ (ordinaryEdgesAt B.G v).card ≤ 3 := by
  classical
  obtain ⟨D⟩ := B.at_vertex dual t v ord
  obtain ⟨i,j,ne,li,lj⟩ := B.two_ordinary_neighbors D dual red blue
  have incident (k) (ok : CutParity.Ordinary B.G (D.neighbor k)) : D.arm k ∈ ordinaryEdgesAt B.G v := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases D.joined k with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨⟨ord,ok⟩,Or.inl trivial⟩
    · exact ⟨⟨ok,ord⟩,Or.inr trivial⟩
  have lower := Finset.one_lt_card.mpr ⟨D.arm i,incident i li,D.arm j,incident j lj,D.arm.injective.ne ne⟩
  exact ⟨lower,(B.subcubic_at dual t v ord).2.1⟩

end
end Multiflow.DoubleClique.Island
