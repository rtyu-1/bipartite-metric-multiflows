import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCleanupMass

/-! The physical score decreases at a genuine loop or degree-two
cleanup, including the case where its two surviving tips are terminals. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeMassOrder
open private strip_eq from Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

theorem pair_score (P : ForkRows 1 G c v) :
    score (PairRowsRead.graph P) (PairRowsRead.cap P)+1≤score G c := by
  have vol := TwoArmSmooth.volume P
  have mass := CleanupMass.pair_le P
  rw [ForkTagPotential.mass_eq,ForkTagPotential.mass_eq] at mass
  change 2*ordinaryMass (PairRowsRead.graph P) (PairRowsRead.cap P)+
    (∑j : Fin (G.nE+1),PairRowsRead.cap P j)+1≤2*ordinaryMass G c+∑j,c j
  change (∑j : Fin (G.nE+1),PairRowsRead.cap P j)+1=∑j,c j at vol
  omega

theorem strip_score (e : Fin G.nE) (pos : 0<c e) (loop : (G.edge e).1=(G.edge e).2) :
    score G (TwoArmSmooth.strip G c)+1≤score G c := by
  have vol := Finset.sum_lt_sum (fun j (_ : j∈Finset.univ) => TwoArmSmooth.strip_le (G:=G) (c:=c) j)
    ⟨e,Finset.mem_univ _,by rwa [strip_eq,if_pos loop]⟩
  have mass := CleanupMass.strip_mass (G:=G) (c:=c)
  rw [ForkTagPotential.mass_eq,ForkTagPotential.mass_eq] at mass
  unfold score
  omega

end Multiflow.DoubleClique.Island.MixedTreeCredit
