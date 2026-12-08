import Multiflow.Center.AdjacentVertices.DoubleStarExteriorRows
import Multiflow.Center.AdjacentVertices.DoubleStarExteriorKeep

/-! Match each one-third capacity modification in the finite certificate to
its physical edge. The two outer incidences at the left center come first. -/
namespace Multiflow.DoubleClique.DoubleStarExterior.Layout
open Island DoubleStar
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

def oneOneModification : ℕ → Modification 4
  | 1 | 4 => .common
  | 2 => .port 0 | 3 => .port 1
  | 5 => .port 2 | 6 => .port 3
  | _ => .full

def oneTwoModification : ℕ → Modification 3
  | 1 => .common
  | 2 => .port 0 | 3 => .port 1
  | _ => .full

theorem kept_one_one (L : Layout G c v w 2 4) (r t : Terminal n m)
    (arms : L.armSide = ![false,true]) (roots : L.armRoot = ![r,t])
    (sides : L.portSide = ![false,false,true,true])
    (p q h b u z : Site n m) (k : ℕ) :
    L.keptBill (oneOneModification k) u z (atPort [p,q,h,b]) =
      keepBill (natural r) [natural t] p q [h,b] k u z := by
  have port0 : atPort [p,q,h,b] (0 : Fin 4) = p := rfl
  have port1 : atPort [p,q,h,b] (1 : Fin 4) = q := rfl
  have port2 : atPort [p,q,h,b] (2 : Fin 4) = h := rfl
  have port3 : atPort [p,q,h,b] (3 : Fin 4) = b := rfl
  simp only [keptBill, arms, roots, sides, Fin.sum_univ_two, Fin.sum_univ_four]
  rcases k with _ | ⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|k⟩⟩⟩⟩⟩⟩
  all_goals simp (config := {decide := true}) [oneOneModification,keepBill,fee,Fin.isValue,port0,port1,port2,port3]; omega

theorem kept_one_two (L : Layout G c v w 3 3) (r t t' : Terminal n m)
    (arms : L.armSide = ![false,true,true]) (roots : L.armRoot = ![r,t,t'])
    (sides : L.portSide = ![false,false,true])
    (p q h u z : Site n m) (k : ℕ) :
    L.keptBill (oneTwoModification k) u z (atPort [p,q,h]) =
      keepBill (natural r) [natural t,natural t'] p q [h] k u z := by
  have port0 : atPort [p,q,h] (0 : Fin 3) = p := rfl
  have port1 : atPort [p,q,h] (1 : Fin 3) = q := rfl
  have port2 : atPort [p,q,h] (2 : Fin 3) = h := rfl
  simp only [keptBill, arms, roots, sides, Fin.sum_univ_three]
  rcases k with _ | ⟨_|⟨_|⟨_|k⟩⟩⟩
  all_goals simp (config := {decide := true}) [oneTwoModification,keepBill,fee,Fin.isValue,port0,port1,port2]; omega

end Multiflow.DoubleClique.DoubleStarExterior.Layout
