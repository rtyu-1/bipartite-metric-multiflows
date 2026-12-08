import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalTwoSplit
import Multiflow.Center.AdjacentVertices.DoubleStarKeepAdapters
import Multiflow.Center.AdjacentVertices.DoubleStarWitnessSeeds
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Realize the one-arm / two-arm model on the original graph. The same
third terminal supplies the all-equal witness in every ordering of both ends. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness DoubleStar
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m} {S : SingleArm D s}

theorem oneTwoLaws (hn : 3≤n) (hm : 3≤m) (W : NaturalArmWitnesses S) (i : Fin 3)
    (x y : Terminal n m) (tx : E.neighbor (0,false)=B.G.terminal x)
    (ty : E.neighbor (0,true)=B.G.terminal y)
    (other : CutParity.Ordinary B.G (E.neighbor (1,true)))
    (sh : Shared D E (port i) (1,false)) :
    dist x y=2 ∧ ∃ a : Terminal n m, dist a x=2 ∧ dist a y=2 ∧ ∀ flip rev : Bool,
      ∃ H : List (Site n m) → ℤ, LocalLaws (armPattern s W.root i flip ++
        (if rev then [natural y,natural x,natural a] else [natural x,natural y,natural a])) H := by
  have dual (G : Network n m) : PinnedDuality G := pinned_minmax G (by omega) (by omega)
  have ei : Function.Injective E.neighbor := by
    obtain ⟨_,_,noPar,_⟩ := B.subcubic_at dual x w E.ordinary
    intro j k eq
    by_contra ne
    exact noPar ⟨E.arm j,E.arm k,E.neighbor k,E.arm.injective.ne ne,
      by rw [B.one]; decide,by rw [B.one]; decide,eq ▸ E.joined j,E.joined k⟩
  obtain ⟨xy,a,ax,ay,bounds⟩ := one_two_seeds_all S W (by omega) (by omega) x y tx ty other sh
  refine ⟨xy,a,ax,ay,?_⟩
  intro flip rev
  let L := oneTwoLayout flip rev sh S.injective ei s x y S.root tx ty
  have ports : L.portVertex = twoPorts D i flip E := by
    funext k
    fin_cases k <;> cases flip <;> rfl
  have roots : L.armRoot = ![s,if rev then y else x,if rev then x else y] := rfl
  have sides : L.portSide = ![false,false,true] := by funext k; fin_cases k <;> rfl
  have arms : L.armSide = ![false,true,true] := by funext k; fin_cases k <;> rfl
  have port_ne (j : Fin 3) : port j ≠ (0,false) :=
    (by decide +kernel : ∀ j : Fin 3, port j ≠ (0,false)) j
  have far : ∀ k t, L.portVertex k ≠ B.G.terminal t := by
    rw [ports]
    intro k
    fin_cases k
    · exact S.ordinary _ (port_ne _)
    · exact S.ordinary _ (port_ne _)
    · exact other
  have glue := L.two_physical_glue dual far s _ _ arms roots sides
    (natural (W.root i)) (natural (W.root (first i flip))) (natural (W.root (second i flip))) (natural a)
    (one_two_split_left flip rev sh S.injective ei s x y S.root tx ty dual)
  have price_eq : L.listPrice = DoubleStarWitness.listPrice B.c v w (twoPorts D i flip E) := by
    funext row
    simp only [Layout.listPrice,DoubleStarWitness.listPrice,reference,baseline,Nat.cast_sum,ports,atPort]
    rfl
  have even : InnerEuler B.G B.c := fun p hp => by rw [B.normal.2 p hp]; decide
  refine ⟨L.listPrice,L.localLaws even _ (by cases rev <;> rfl) ?_ ?_⟩
  · cases rev <;> exact glue
  · rw [price_eq]
    exact bounds flip rev

end Multiflow.DoubleClique.DoubleStarExterior
