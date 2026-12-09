import Multiflow.Center.Configuration.DoubleCliqueArmedSplitMarked
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBranches

/-! Exact loss of all three complete splits in an arbitrary unique-center
obstruction, in terminal-distance units (one is half the reward of a
monochromatic route). -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
open CenterSplit
noncomputable section
open scoped Classical
variable {n m : ℕ}

/-- The three optimizers can be chosen jointly, on their actual physical
split networks. Each has price exactly one below the original ceiling. -/
theorem CenterCase.three_unit_losses (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
      (h : Pinned (D.permuted outsidePair).network),
      f ∈ minimizers _ (D.permuted (Equiv.refl _)).capacity ∧ g ∈ minimizers _ (D.permuted uncross).capacity ∧
      h ∈ minimizers _ (D.permuted outsidePair).capacity ∧
      pinnedCost (D.permuted (Equiv.refl _)).capacity f + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted uncross).capacity g + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted outsidePair).capacity h + 1 = terminalCeiling B.G B.c := by
  by_cases linked : ∃ i j : FourPorts, i ≠ j ∧ Relation.ReflTransGen (ExteriorLink D) (D.neighbor i) (D.neighbor j)
  · obtain ⟨i,j,ne,path⟩ := linked
    exact unit_losses_on_exterior_connection B D dual i j ne path
  · apply unit_losses_of_exterior_baseline B D dual
    apply outside_ge_of_separate B D
    intro i j ne path
    exact linked ⟨i,j,ne,path⟩

/-- The optimizing stock on any specified complete split loses exactly
one unit. The theorem applies equally after permuting the four ports. -/
theorem CenterCase.every_split_unit_loss (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (f : Pinned D.network) (S : Stock D.network),
      Optimal D.network D.capacity S ∧ f ∈ minimizers D.network D.capacity ∧
      value S = pinnedCost D.capacity f ∧ value S + 1 = terminalCeiling B.G B.c := by
  obtain ⟨f,g,h,mf,_,_,loss,_,_⟩ := B.three_unit_losses D dual
  obtain ⟨_,p,S,_,opt,mp,eq,_,_⟩ := B.split_certificate D (dual _)
  have mine : f ∈ minimizers D.network D.capacity := mf
  have best := (mem_minimizers _ _).mp mine p
  have other := (mem_minimizers _ _).mp mp f
  have price : pinnedCost D.capacity f = pinnedCost D.capacity p := le_antisymm best other
  change pinnedCost D.capacity f + 1 = terminalCeiling B.G B.c at loss
  exact ⟨p,S,opt,mp,eq,by linarith⟩

end
end Multiflow.DoubleClique.Island