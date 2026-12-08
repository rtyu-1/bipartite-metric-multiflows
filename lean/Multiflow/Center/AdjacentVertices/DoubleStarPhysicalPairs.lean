import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalLayout
import Multiflow.Center.AdjacentVertices.DoubleStarExteriorRows

/-! The three chord pairings at a one-arm star in the order used by the
certificate. The four-slot tables allow either order of the two outer leaves. -/
namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness
variable {n m : ℕ}

private def ports (i : Fin 3) (flip : Bool) : Fin 4 → FourPorts :=
  ![(0,false), SingleArm.port i, SingleArm.port (nextPort i flip), SingleArm.port (otherPort i flip)]

private def position (i : Fin 3) (flip : Bool) (t : FourPorts) : Fin 4 :=
  if t=(0,false) then 0 else if t=SingleArm.port i then 1 else if t=SingleArm.port (nextPort i flip) then 2 else 3

private theorem pos_at (i : Fin 3) (flip : Bool) (a : Fin 4) : position i flip (ports i flip a)=a :=
  (by decide +kernel : ∀ i flip a, position i flip (ports i flip a)=a) i flip a

def splitLabels (i : Fin 3) (flip : Bool) (r u a b : Site n m) (t : FourPorts) : Site n m :=
  ![r,u,a,b] (position i flip t)

theorem splitLabels_at (i : Fin 3) (flip : Bool) (r u a b : Site n m) :
    splitLabels i flip r u a b (0,false)=r ∧ splitLabels i flip r u a b (SingleArm.port i)=u ∧
    splitLabels i flip r u a b (SingleArm.port (nextPort i flip))=a ∧
    splitLabels i flip r u a b (SingleArm.port (otherPort i flip))=b := by
  have atIndex (t) : splitLabels i flip r u a b (ports i flip t) = ![r,u,a,b] t := by
    rw [splitLabels, pos_at]
  exact ⟨atIndex 0, atIndex 1, atIndex 2, atIndex 3⟩

private def chordSlot (i : Fin 3) (flip : Bool) (k : Fin 3) (t : FourPorts) : FourPorts :=
  if t=(0,false) then ports i flip 1 else if t=(0,true) then ports i flip (![0,2,3] k)
  else if t=(1,false) then ports i flip (![2,0,0] k) else ports i flip (![3,3,2] k)

noncomputable def splitPairing (i : Fin 3) (flip : Bool) (k : Fin 3) : Equiv.Perm FourPorts :=
  Equiv.ofBijective (chordSlot i flip k)
    ((by decide +kernel : ∀ i l k, Function.Bijective (chordSlot i l k)) i flip k)

theorem split_chords (i : Fin 3) (flip : Bool) (k : Fin 3) (r u a b : Site n m) :
    chords (splitPairing i flip k) (splitLabels i flip r u a b) =
    match k.val with
    | 0 => siteDist u r + siteDist a b
    | 1 => siteDist u a + siteDist r b
    | _ => siteDist u b + siteDist r a := by
  fin_cases k <;> simp [chords,Fin.sum_univ_two,splitPairing,chordSlot,splitLabels,pos_at]

theorem remainingFee (i : Fin 3) (flip : Bool) (r u a b z : Site n m) :
    (∑ t : FourPorts, if t=SingleArm.port i then 0 else siteDist z (splitLabels i flip r u a b t))
    = siteDist z r + siteDist z a + siteDist z b := by
  let e := Equiv.ofBijective (ports i flip)
    ((by decide +kernel : ∀ i l, Function.Bijective (ports i l)) i flip)
  rw [← Equiv.sum_comp e (fun t : FourPorts =>
    if t=SingleArm.port i then 0 else siteDist z (splitLabels i flip r u a b t))]
  have eval (t) : splitLabels i flip r u a b (ports i flip t) = ![r,u,a,b] t := by
    rw [splitLabels,pos_at]
  have neq := (by decide +kernel : ∀ i l, ports i l 0 ≠ SingleArm.port i ∧
    ports i l 2 ≠ SingleArm.port i ∧ ports i l 3 ≠ SingleArm.port i) i flip
  simp only [Fin.sum_univ_four, e, Equiv.ofBijective_apply, eval, if_neg neq.1, if_neg neq.2.1,
    if_neg neq.2.2,show ports i flip 1 = SingleArm.port i from rfl,if_pos rfl,add_zero]
  rfl

end Multiflow.DoubleClique.DoubleStarExterior
