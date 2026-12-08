import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborDeficit

/-! On a shared half unit, the root on the outer fragment can be fixed
even when its opposite endpoint varies from path to path. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV}
  {E : FourFork B.G B.c w} {s : Terminal n m}

/-- A positive shared load supplies a partner on the root's own bank. -/
theorem shared_partner_exists (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i : Fin 3) (half : load F ((ports E).edge (ordinaryPort i)) = 1/2)
    (rooted : ∀ a∈F, 0<a.2 → a.1.uses ((ports E).edge (ordinaryPort i))=true →
      a.1.src=s ∨ a.1.dst=s) : ∃ c, dist s c=2 := by
  let P := ports E
  let I := ordinaryPort i
  have self : mass F P I I=load F (P.edge I) := by
    simpa only [mass,double,Bool.and_self,single] using measure_port P F I
  have positive : 0<mass F P I I := by rw [self,half]; norm_num
  obtain ⟨a,mem,pos,used,_⟩ := positive_turn F P I I valid.1 positive
  have two := sat.2 a mem pos
  rcases rooted a mem pos used with h|h
  · exact ⟨a.1.dst,h ▸ two⟩
  · have flip : dist a.1.dst a.1.src=dist a.1.src a.1.dst := by exact_mod_cast NeighborBounds.sym a.1.dst a.1.src
    exact ⟨a.1.src,h ▸ flip.trans two⟩

/-- The partner chosen inside one directed turn need not be the partner
chosen for any other route. On a bypass of the shared port the root
chosen from the shared positive stock serves as an unused placeholder. -/
theorem shared_partner_on_turn {u v s : Terminal n m} {l r I : Fin 4}
    (fallback : ∃ c, dist s c=2) (two : dist u v=2) (lr : l≠r)
    (entry : l=I → u=s) (exit : r=I → v=s) :
    ∃ c, dist s c=2 ∧ (l=I → u=s ∧ v=c) ∧ (r=I → u=c ∧ v=s) := by
  by_cases hl : l=I
  · have hr : r≠I := fun e => lr (hl.trans e.symm)
    obtain rfl := entry hl
    exact ⟨v,two,fun _ => ⟨rfl,rfl⟩,fun e => (hr e).elim⟩
  by_cases hr : r=I
  · obtain rfl := exit hr
    have flip : dist v u=dist u v := by exact_mod_cast NeighborBounds.sym v u
    exact ⟨u,flip.trans two,fun e => (hl e).elim,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨c,sc⟩ := fallback
  exact ⟨c,sc,fun e => (hl e).elim,fun e => (hr e).elim⟩

end
end Karzanov.DoubleClique.Island.ExteriorPrice
