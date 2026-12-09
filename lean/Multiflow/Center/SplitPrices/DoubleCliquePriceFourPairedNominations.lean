import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerIncompatible
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPairedGates

/-! Orienting both forks on the same physical record interchanges the
two original natural roots. Hence the two local nomination systems act
on the same two banks of true terminals. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.PairedGates
noncomputable section
open PhysicalCorner
open private neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {e : Fin B.G.nE} (P : PairedGates B e)

theorem opposite_gate (a : Bool) : (P.fork a).neighbor (0,false)=gateVertex e (!a) := by
  have edge := (P.fork a).joined (0,false)
  rw [P.main] at edge
  apply neighbor_unique edge
  cases a
  · exact Or.inl (Prod.eta _).symm
  · exact Or.inr (Prod.eta _).symm

/-- The pins are obtained from the original slack-one row with no stock
or destination choices required of the caller. -/
theorem nominations (dual : ∀ H : Network n m, PinnedDuality H) (rho : Pinned B.G)
    (slack : pinnedCost B.c rho=terminalCeiling B.G B.c+1) (four : price rho e=4) :
    ∃ s t : Terminal n m, rho.val (gateVertex e false)=natural s ∧ rho.val (gateVertex e true)=natural t ∧
      dist s t=2 ∧ dist s (P.protectedRoot false)=1 ∧ dist t (P.protectedRoot true)=1 ∧
      Nonempty (Nominations (P.fork false) (terminalCeiling B.G B.c) s t (P.protectedRoot false)) ∧
      Nonempty (Nominations (P.fork true) (terminalCeiling B.G B.c) t s (P.protectedRoot true)) := by
  have each (j : Bool) := original_centered_nominations B dual (P.fork j) rho slack
    ((congrArg (price rho) (P.main j)).trans four) (P.ordinaryNeighbors j _ (by decide)) (P.protectedRoot j) (P.arm j)
  obtain ⟨s,t,ls,lt,st,sm,N⟩ := each false
  obtain ⟨r,q,rr,rq,_,rm,M⟩ := each true
  rw [opposite_gate] at lt rq
  have rt : r=t := roots_equal (rr.symm.trans lt)
  have qs : q=s := roots_equal (rq.symm.trans ls)
  subst r q
  exact ⟨s,t,ls,lt,st,sm,rm,N,M⟩

end
end Multiflow.DoubleClique.Island.PriceFour.PairedGates
