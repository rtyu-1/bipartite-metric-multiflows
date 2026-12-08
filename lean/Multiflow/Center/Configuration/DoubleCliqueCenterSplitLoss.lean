import Multiflow.Center.Configuration.DoubleCliqueCenterSplitPrice
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-! Bounds and rigidity of an individual split blocker. All sizes of
the two terminal classes are allowed. In units of terminal distance
two, a loss of three forces two constant, distinct monochromatic pairs
of natural outside labels. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem rad_bound (a : Site n m) : siteDist .center a ≤ 2 := by cases a <;> simp [siteDist]

private theorem rad_two (a : Site n m) (h : siteDist .center a = 2) :
    ∃ t, a = natural t := by
  cases a with
  | left i => exact ⟨.inl i,rfl⟩
  | right j => exact ⟨.inr j,rfl⟩
  | center => contradiction
  | midpoint i j => simp [siteDist] at h

private theorem canonical_pair {x y : Fin G.nV} (ne : x ≠ y) :
    let pin := (SaturatedCenter.pin G).val
    siteDist .center (pin x) + siteDist .center (pin y) ≤ siteDist (pin x) (pin y) + 2 := by
  dsimp only
  by_cases hx : ∃ s, x = G.terminal s
  · obtain ⟨s,rfl⟩ := hx
    rw [(SaturatedCenter.pin G).property]
    by_cases hy : ∃ t, y = G.terminal t
    · obtain ⟨t,rfl⟩ := hy
      have st : s ≠ t := fun eq => ne (congrArg G.terminal eq)
      rw [(SaturatedCenter.pin G).property]
      cases s <;> cases t <;> simp_all [natural,siteDist,leftPrice,rightPrice]
    · rw [SaturatedCenter.pin_ordinary (fun t h => hy ⟨t,h⟩)]
      cases s <;> simp [natural,siteDist,leftPrice,rightPrice]
  · rw [SaturatedCenter.pin_ordinary (fun t h => hx ⟨t,h⟩)]
    simp [siteDist]

private theorem canonical_spokes (D : FourFork G c v) (g : Pinned D.network)
    (simple : Function.Injective D.neighbor)
    (h : D.asRows.replacement g .center = SaturatedCenter.pin G) :
    D.asRows.starCharge g .center ≤ D.asRows.chordCharge g + 4 := by
  have same (i) : D.asRows.portLabel g i = (SaturatedCenter.pin G).val (D.neighbor i) := by
    rw [← h]
    exact (D.asRows.replacement_off g .center _ (D.away i)).symm
  have rows (i : Fin 2) := canonical_pair (G := G) (x := D.neighbor (i,false))
    (y := D.neighbor (i,true)) (fun eq => Bool.noConfusion (congrArg Prod.snd (simple eq)))
  dsimp only at rows
  have r0 := rows 0
  have r1 := rows 1
  simp only [ForkRows.starCharge,ForkRows.chordCharge,same,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two]
  omega

theorem CenterCase.neighbors_injective (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H) (t : Terminal n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) : Function.Injective D.neighbor := by
  have loops := B.loopScan (by decide) dual t v D.ordinary
  have apart := B.parallelScan (by decide) dual v D.ordinary loops
  intro i j same
  by_contra ne
  exact apart ⟨D.arm i,D.arm j,D.neighbor j,D.arm.injective.ne ne,
    by rw [D.live]; decide,by rw [D.live]; decide,same ▸ D.joined i,D.joined j⟩

/-- The only possible three-unit loss has no chord cost. Every original
spoke of the extension at the center has doubled price two, and that
extension lies exactly one objective unit above the parent optimum. -/
theorem CenterCase.split_loss_rigidity (B : CenterCase n m centerOrigin)
    (dual : ∀ H : Network n m, PinnedDuality H) (t : Terminal n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) :
    ∃ (loss : ℕ) (g : Pinned D.network) (S : Stock D.network),
      1 ≤ loss ∧ loss ≤ 3 ∧ Optimal D.network D.capacity S ∧
      g ∈ minimizers D.network D.capacity ∧ value S = pinnedCost D.capacity g ∧
      value S + (loss : ℝ) = terminalCeiling B.G B.c ∧
      (loss = 3 → ∃ s u : Terminal n m, dist s u = 2 ∧
        (∀ b, D.asRows.portLabel g (0,b) = natural s) ∧
        (∀ b, D.asRows.portLabel g (1,b) = natural u) ∧
        pinnedCost B.c (D.asRows.replacement g .center) = terminalCeiling B.G B.c + 1) := by
  obtain ⟨k,g,S,pos,opt,min,tight,loss,test⟩ := B.split_certificate D (dual _)
  let L := D.asRows.portLabel g
  have stars : D.asRows.starCharge g .center =
      siteDist .center (L (0,true)) + siteDist .center (L (0,false)) +
      (siteDist .center (L (1,true)) + siteDist .center (L (1,false))) := by
    simp only [ForkRows.starCharge,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,L]
  have chords : D.asRows.chordCharge g =
      siteDist (L (0,false)) (L (0,true)) + siteDist (L (1,false)) (L (1,true)) := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,L]
  have p0 := rad_bound (L (0,true))
  have p1 := rad_bound (L (0,false))
  have p2 := rad_bound (L (1,true))
  have p3 := rad_bound (L (1,false))
  have base := (test .center).1
  by_cases center : D.asRows.replacement g .center = SaturatedCenter.pin B.G
  · have lim := canonical_spokes D g (B.neighbors_injective dual t D) center
    exact ⟨k,g,S,pos,by omega,opt,min,tight,loss,fun big => by omega⟩
  have strong := (test .center).2 center
  refine ⟨k,g,S,pos,by omega,opt,min,tight,loss,?_⟩
  rintro rfl
  have zero : D.asRows.chordCharge g = 0 := by omega
  have site (i : Fin 2) : L (i,false) = L (i,true) := by
    apply (siteDist_eq_zero _ _).mp
    fin_cases i <;> dsimp <;> omega
  obtain ⟨s,hs⟩ := rad_two (L (0,true)) (by omega)
  obtain ⟨u,hu⟩ := rad_two (L (1,true)) (by omega)
  have ss (b : Bool) : D.asRows.portLabel g (0,b) = natural s := by
    cases b <;> first | exact hs | exact (site 0).trans hs
  have uu (b : Bool) : D.asRows.portLabel g (1,b) = natural u := by
    cases b <;> first | exact hu | exact (site 1).trans hu
  have choose (a : Site n m) : 6 ≤ 2*siteDist a (natural s) + 2*siteDist a (natural u) := by
    have row := (test a).1
    simp only [ForkRows.starCharge,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,ss,uu] at row
    omega
  have far := choose (natural s)
  rw [(siteDist_eq_zero _ _).mpr rfl,natural_distance] at far
  have tri : dist s u = 2 := by
    have diameter : dist s u ≤ 2 := by cases s <;> cases u <;> simp [dist] <;> split <;> decide
    omega
  have total : D.asRows.starCharge g .center = 8 := by omega
  have eq := D.asRows.price_replacement g .center
  rw [zero,total] at eq
  change 2 * pinnedCost B.c _ + _ = 2 * pinnedCost D.capacity g + _ at eq
  refine ⟨s,u,tri,ss,uu,?_⟩
  norm_num at eq loss
  linarith

end
end Multiflow.DoubleClique.Island
