import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPairedGates
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
open scoped Classical
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-- Label both physical endpoints of any putative price-four edge.
The choice of their two ordinary partners is unrestricted. -/
theorem exists_paired_gates {n m : ℕ} (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4) :
    Nonempty (PairedGates B e) := by
  classical
  obtain ⟨s,_,_,_,_⟩ := natural_pair four
  have pick (b : Bool) : ∃ j : Fin B.G.nE, IsOrdinaryEdge B.G j ∧ j≠e ∧
      ((B.G.edge j).1=gateVertex e b ∨ (B.G.edge j).2=gateVertex e b) := by
    have ov : CutParity.Ordinary B.G (gateVertex e b) := by cases b; exact oe.1; exact oe.2
    have atE : (B.G.edge e).1=gateVertex e b ∨ (B.G.edge e).2=gateVertex e b := by cases b <;> simp [gateVertex]
    obtain ⟨D⟩ := B.at_vertex dual s _ ov
    obtain ⟨i,hi⟩ := D.cover e (by rw [B.one]; decide) atE
    have ends := D.joined i
    rw [hi] at ends
    have oi : CutParity.Ordinary B.G (D.neighbor i) := by
      rcases ends with h|h
      · simpa only [h] using oe.2
      · simpa only [h] using oe.1
    obtain ⟨_,_,_,h,_,_,_,_,_,_,ord,_⟩ := original_gate B dual D f slack i (by rwa [hi]) oi
    have other : ∀ h i : FourPorts, ∃ j : FourPorts, j ≠ h ∧ j ≠ i := by decide +kernel
    obtain ⟨j,jh,ji⟩ := other h i
    have ordinary : IsOrdinaryEdge B.G (D.arm j) := by
      rcases D.joined j with k|k <;> rw [IsOrdinaryEdge,k]
      · exact ⟨ov,ord j jh⟩
      · exact ⟨ord j jh,ov⟩
    exact ⟨D.arm j,ordinary,fun eq => ji (D.arm.injective (eq.trans hi.symm)),incident (D.joined j)⟩
  choose chosen ord away inc using pick
  obtain ⟨P,_⟩ := pairedGates_of_selected B dual e oe f slack four chosen ord away inc
  exact ⟨P⟩

end Multiflow.DoubleClique.Island.PriceFour
