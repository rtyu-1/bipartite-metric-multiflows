import Multiflow.Center.AdjacentVertices.DoubleStarKeepAdapters
import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalSplitRows
import Multiflow.Center.AdjacentVertices.DoubleStarWitnessSeeds

/-! The finite double-star test applies to the list-indexed exterior price of
two actual adjacent one-arm centers, with either ordering of the outer ports. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

theorem oneOneLaws (hn : 3 ≤ n) (hm : 3 ≤ m) {S : SingleArm D s} {T : SingleArm E t}
    (W : NaturalArmWitnesses S) (V : NaturalArmWitnesses T) (i j : Fin 3)
    (shared : Shared D E (port i) (port j)) (l h : Bool) :
    DoubleStar.LocalLaws (armPattern s W.root i l ++ armPattern t V.root j h)
      (oneOneLayout l h shared S.injective T.injective s t S.root T.root).listPrice := by
  let L := oneOneLayout l h shared S.injective T.injective s t S.root T.root
  have dual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  have even : InnerEuler B.G B.c := by
    intro u ordinary
    rw [B.normal.2 u ordinary]
    decide
  have arms : L.armSide = ![false,true] := by funext k; fin_cases k <;> rfl
  have sides : L.portSide = ![false,false,true,true] := by funext k; fin_cases k <;> rfl
  have apart : ∀ k : Fin 3, port k ≠ (0,false) := by decide
  have far (k) (r : Terminal n m) : L.portVertex k ≠ B.G.terminal r := by
    fin_cases k
    · exact S.ordinary _ (apart (nextPort i l)) r
    · exact S.ordinary _ (apart (otherPort i l)) r
    · exact T.ordinary _ (apart (nextPort j h)) r
    · exact T.ordinary _ (apart (otherPort j h)) r
  apply L.localLaws even _ (by rfl)
  · exact L.one_physical_glue dual far s t arms rfl sides _ _ _ _ _ _
      (oneOneSplitLeft S T shared l h dual) (oneOneSplitRight S T shared l h dual)
  · have ports : L.portVertex = onePorts D i l E j h := by
      funext k
      fin_cases k <;> cases l <;> cases h <;> rfl
    intro z member
    have upper := one_one_seeds S T W V shared l h z member
    simpa only [Layout.listPrice,ports,DoubleStarWitness.listPrice,atPort,
      reference,Nat.cast_sum,baseline] using upper

end Multiflow.DoubleClique.DoubleStarExterior
