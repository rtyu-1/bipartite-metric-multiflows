import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeTurnKinds
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners

/-! Both free ports at an interior point of the natural-end interpolation
carry positive traffic from the same price-three edge. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit PriceFour
open private other_used from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts
variable {n m : ℕ}

theorem interior_partners (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    {s t b : Terminal n m} (pair : RootPair (f.val x) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (third : load F ((ports D).edge 0)=1/3)
    (small1 : load F ((ports D).edge 1)<5/6) (small3 : load F ((ports D).edge 3)<5/6) :
    ∀ j : Fin 4, j=1 ∨ j=3 → ∃ z∈F, 0<z.2 ∧ z.1.uses ((ports D).edge 0)=true ∧
      z.1.uses ((ports D).edge j)=true := by
  intro j hj
  let P := ports D
  have complement : ∃ k : Fin 4, k≠0 ∧ load F (P.edge k)<5/6 ∧
      ∀ l : Fin 4, l=0 ∨ l=2 ∨ l=k ∨ l=j := by
    rcases hj with rfl|rfl
    · exact ⟨3,by decide,small3,by decide +kernel⟩
    · exact ⟨1,by decide,small1,by decide +kernel⟩
  obtain ⟨k,hk,small,cover⟩ := complement
  have gap : load F (P.edge k)-load F (P.edge 0)<1/2 := by linarith only [third,small]
  obtain ⟨z,mem,pos,main,skip⟩ := bypass_partner_of_gap B dual D F feas sat (slot 0) (slot k)
    (slot_bijective.1.ne hk) gap
  have used : z.1.uses (P.edge 0)=true := main
  obtain ⟨l,other,hit⟩ := other_used D B.one z.1 0 used
  refine ⟨z,mem,pos,main,?_⟩
  rcases cover l with rfl|rfl|rfl|rfl
  · exact (other rfl).elim
  · exact (disjoint_turns D f pair arm sb z.1 (sat.2 z mem pos) (geo z mem pos) ⟨used,hit⟩).elim
  · change z.1.uses (P.edge l)=false at skip
    exact False.elim (Bool.noConfusion (hit.symm.trans skip))
  · exact hit

end
end Multiflow.DoubleClique.Island.PriceThree
