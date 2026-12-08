import Multiflow.Center.AdjacentVertices.DoubleStarExteriorSplit
import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalPairs

/-! The three split inequalities for a one-arm star beside a two-arm star.
The two terminal arms of the surviving right star may be ordered either way. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness DoubleStar
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}
  {D : FourFork G c v} {E : FourFork G c w} {i : Fin 3}

def oneTwoLayout (flip rev : Bool) (sh : Shared D E (port i) (1,false))
    (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
    (s x y : Terminal n m) (ds : D.neighbor (0,false)=G.terminal s)
    (tx : E.neighbor (0,false)=G.terminal x) (ty : E.neighbor (0,true)=G.terminal y) :
    Layout G c v w 3 3 :=
  ofForks (oneTwoOrder i flip rev) sh di ei ![s, if rev then y else x, if rev then x else y] (by
    intro k
    fin_cases k
    · exact ds
    · cases rev
      · exact tx
      · exact ty
    · cases rev
      · exact ty
      · exact tx)

private def rightLabels (x y : Terminal n m) (C u : Site n m) (t : FourPorts) : Site n m :=
  if t.1 = 0 then if t.2 then natural y else natural x else if t.2 then C else u

private theorem rightFee (x y : Terminal n m) (C u : Site n m) (rev : Bool) :
    (∑ t : FourPorts, if t=(1,false) then 0 else siteDist u (rightLabels x y C u t)) =
      fee u [natural (if rev then y else x),natural (if rev then x else y),C] := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  cases rev <;> simp [Fin.sum_univ_two, rightLabels, fee] <;> omega

theorem one_two_split_left {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
    {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {i : Fin 3}
    (flip rev : Bool) (sh : Shared D E (port i) (1,false))
    (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
    (s x y : Terminal n m) (ds : D.neighbor (0,false)=B.G.terminal s)
    (tx : E.neighbor (0,false)=B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    (dual : ∀ H : Network n m, PinnedDuality H) (A B' C u : Site n m) (k : Fin 3) :
    -(splitBill (natural s) A B' [natural (if rev then y else x),natural (if rev then x else y),C] k.val u : ℤ)
      ≤ 3*(oneTwoLayout flip rev sh di ei s x y ds tx ty).listPrice [A,B',C] := by
  let P := oneTwoOrder i flip rev
  let roots := ![s, if rev then y else x, if rev then x else y]
  let L := oneTwoLayout flip rev sh di ei s x y ds tx ty
  let left := splitLabels i flip (natural s) u A B'
  let right := rightLabels x y C u
  have term : ∀ t, spokeVertex D E (P.slots (.inl t)) = B.G.terminal (roots t) := by
    intro t
    fin_cases t
    · exact ds
    · cases rev
      · exact tx
      · exact ty
    · cases rev
      · exact ty
      · exact tx
  have eqs := splitLabels_at i flip (natural s) u A B'
  have fixed : ∀ t, pick left right (P.slots (.inl t)) = natural (roots t) := by
    intro t
    fin_cases t
    · exact eqs.1
    · cases rev <;> rfl
    · cases rev <;> rfl
  have leaves : ∀ t, pick left right (P.slots (.inr t)) = atPort [A,B',C] t := by
    intro t
    fin_cases t
    · exact eqs.2.2.1
    · exact eqs.2.2.2
    · rfl
  have h := split_lower_left P sh di ei roots term dual (atPort [A,B',C]) u
    (splitPairing i flip k) left right eqs.2.1 fixed leaves
  change -(↑(6+3*((∑ t : FourPorts, if t=(1,false) then 0 else siteDist u (rightLabels x y C u t)) +
    chords (splitPairing i flip k) (splitLabels i flip (natural s) u A B')) : ℕ) : ℤ) ≤ 3*L.listPrice [A,B',C] at h
  rw [rightFee x y C u rev,split_chords] at h
  exact h

end Multiflow.DoubleClique.DoubleStarExterior
