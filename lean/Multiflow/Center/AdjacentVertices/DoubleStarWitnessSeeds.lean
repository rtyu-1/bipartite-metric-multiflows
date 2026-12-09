import Multiflow.Center.AdjacentVertices.DoubleStarWitness
import Multiflow.Center.AdjacentVertices.DoubleStarBounds

/-! Translate physical split witnesses to the input rows of the finite
two-star certificate, including both choices of the outer port order. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarWitness
open Island Island.ExteriorPrice DoubleStarExterior

variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} {D : FourFork B.G B.c v}
  {E : FourFork B.G B.c w} {s t : Terminal n m}

noncomputable def listPrice {G : Network n m} (c : Fin G.nE → ℕ) (v w : Fin G.nV)
    {d : ℕ} (ports : Fin d → Fin G.nV) (row : List (Site n m)) : ℤ :=
  price c v w ports (baseline G c) fun j => row.getD j.val .center

private theorem decode4 (a b c d : Site n m) :
    (fun j : Fin 4 => [a,b,c,d].getD j.val .center) = ![a,b,c,d] := by
  funext j; fin_cases j <;> rfl

private theorem decode3 (a b c : Site n m) :
    (fun j : Fin 3 => [a,b,c].getD j.val .center) = ![a,b,c] := by
  funext j; fin_cases j <;> rfl

private theorem three_seeds (H : List (Site n m) → ℤ) (right : Bool)
    (other : List (Site n m)) (i : Fin 3) (flip : Bool)
    (S : SingleArm D s) (A : NaturalArmWitnesses S)
    (bound : ∀ k : Fin 3,
      let U := barrierRow s (A.root k) k
      let z := DoubleStar.witnessSeed right (U i) (U (first i flip)) (U (second i flip)) other
      H z.1 ≤ z.2) :
    ∀ z ∈ DoubleStar.oneArmSeeds right (natural s) (natural (A.root i))
        (natural (A.root (first i flip))) (natural (A.root (second i flip))) other,
      H z.1 ≤ z.2 := by
  have distinct : i ≠ first i flip ∧ i ≠ second i flip ∧ first i flip ≠ second i flip := by
    exact (by decide +kernel : ∀ i : Fin 3, ∀ b : Bool,
      i ≠ first i b ∧ i ≠ second i b ∧ first i b ≠ second i b) i flip
  intro z hz
  simp only [DoubleStar.oneArmSeeds,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · simpa only [barrierRow,barrier,if_pos rfl,if_neg distinct.1,if_neg distinct.2.1] using bound i
  · simpa only [barrierRow,barrier,if_pos rfl,if_neg distinct.1.symm,if_neg distinct.2.2] using bound (first i flip)
  · simpa only [barrierRow,barrier,if_pos rfl,if_neg distinct.2.1.symm,if_neg distinct.2.2.symm] using bound (second i flip)

def armPattern (s : Terminal n m) (r : Fin 3 → Terminal n m) (i : Fin 3) (flip : Bool) :=
  [natural s,natural (r i),natural (r (first i flip)),natural (r (second i flip))]

/-- Each of the six initial upper rows of the one-arm/one-arm enumeration
holds for the very same minimum on the physical two-star exterior. -/
theorem one_one_seeds (S : SingleArm D s) (T : SingleArm E t) (A : NaturalArmWitnesses S)
    (C : NaturalArmWitnesses T) {i j : Fin 3} (J : Shared D E (SingleArm.port i) (SingleArm.port j))
    (flip rev : Bool) :
    ∀ z ∈ DoubleStar.seedsFor (armPattern s A.root i flip ++ armPattern t C.root j rev),
      listPrice B.c v w (onePorts D i flip E j rev) z.1 ≤ z.2 := by
  intro z hz
  let H := listPrice B.c v w (onePorts D i flip E j rev)
  change z ∈ DoubleStar.oneArmSeeds false (natural s) (natural (A.root i)) (natural (A.root (first i flip)))
    (natural (A.root (second i flip))) [natural t] ++
    DoubleStar.oneArmSeeds true (natural t) (natural (C.root j)) (natural (C.root (first j rev)))
    (natural (C.root (second j rev))) [natural s] at hz
  rcases List.mem_append.mp hz with left|right
  · apply three_seeds H false [natural t] i flip S A _ z left
    intro k
    let U := barrierRow s (A.root k) k
    change price B.c v w _ (baseline B.G B.c)
      (fun a : Fin 4 => [U (first i flip),U (second i flip),U i,U i].getD a.val .center) ≤ _
    rw [decode4]
    simpa [DoubleStar.witnessSeed,DoubleStar.fee] using one_one_left S T J flip rev U (A.price k)
  · apply three_seeds H true [natural s] j rev T C _ z right
    intro k
    let U := barrierRow t (C.root k) k
    change price B.c v w _ (baseline B.G B.c)
      (fun a : Fin 4 => [U j,U j,U (first j rev),U (second j rev)].getD a.val .center) ≤ _
    rw [decode4]
    simpa [DoubleStar.witnessSeed,DoubleStar.fee] using one_one_right S T J flip rev U (C.price k)

/-- The two-arm split supplies the third distinct root of its color. The
three rows from the one-arm endpoint and the all-equal row from that split
hold simultaneously on the physical exterior. -/
theorem one_two_seeds_all (S : SingleArm D s) (A : NaturalArmWitnesses S) (hn : 0<n) (hm : 0<m)
    (x y : Terminal n m) (tx : E.neighbor (0,false)=B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    (other : CutParity.Ordinary B.G (E.neighbor (1,true))) {i : Fin 3}
    (J : Shared D E (SingleArm.port i) (1,false)) :
    dist x y=2 ∧ ∃ a : Terminal n m, dist a x=2 ∧ dist a y=2 ∧ ∀ flip rev : Bool,
       ∀ z ∈ DoubleStar.seedsFor (armPattern s A.root i flip ++ (if rev then [natural y,natural x,natural a] else [natural x,natural y,natural a])),
        listPrice B.c v w (twoPorts D i flip E) z.1 ≤ z.2 := by
  obtain ⟨xy,a,ax,ay,origin⟩ := one_two_right_all S hn hm x y tx ty other J
  refine ⟨xy,a,ax,ay,?_⟩
  intro flip rev z hz
  have exchange (r p q t : Site n m) :
      DoubleStar.oneArmSeeds false r p q t [natural y,natural x] =
      DoubleStar.oneArmSeeds false r p q t [natural x,natural y] := by
    simp [DoubleStar.oneArmSeeds,DoubleStar.witnessSeed,DoubleStar.fee,Nat.add_comm]
  have hz' : z ∈ DoubleStar.seedsFor (armPattern s A.root i flip ++ [natural x,natural y,natural a]) := by
    cases rev
    · exact hz
    · simpa only [armPattern,List.cons_append,List.nil_append,if_true,DoubleStar.seedsFor,exchange] using hz
  let H := listPrice B.c v w (twoPorts D i flip E)
  change z ∈ DoubleStar.oneArmSeeds false (natural s) (natural (A.root i)) (natural (A.root (first i flip)))
    (natural (A.root (second i flip))) [natural x,natural y] ++
    [([natural a,natural a,natural a],-6-(siteDist (natural s) (natural a) : ℤ))] at hz'
  rcases List.mem_append.mp hz' with left|right
  · apply three_seeds H false [natural x,natural y] i flip S A _ z left
    intro k
    let U := barrierRow s (A.root k) k
    change price B.c v w _ (baseline B.G B.c)
      (fun a : Fin 3 => [U (first i flip),U (second i flip),U i].getD a.val .center) ≤ _
    rw [decode3]
    simpa [DoubleStar.witnessSeed,DoubleStar.fee] using one_two_left S x y tx ty J flip U (A.price k)
  · obtain rfl := List.mem_singleton.mp right
    change price B.c v w _ _ (fun j : Fin 3 => [natural a,natural a,natural a].getD j.val .center) ≤ _
    rw [decode3]
    exact origin flip

theorem one_two_seeds (S : SingleArm D s) (A : NaturalArmWitnesses S) (hn : 0<n) (hm : 0<m)
    (x y : Terminal n m) (tx : E.neighbor (0,false)=B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    (other : CutParity.Ordinary B.G (E.neighbor (1,true))) {i : Fin 3}
    (J : Shared D E (SingleArm.port i) (1,false)) (flip : Bool) :
    dist x y=2 ∧ ∃ a : Terminal n m, dist a x=2 ∧ dist a y=2 ∧
       ∀ z ∈ DoubleStar.seedsFor (armPattern s A.root i flip ++ [natural x,natural y,natural a]),
        listPrice B.c v w (twoPorts D i flip E) z.1 ≤ z.2 := by
  obtain ⟨xy,a,ax,ay,all⟩ := one_two_seeds_all S A hn hm x y tx ty other J
  exact ⟨xy,a,ax,ay,all flip false⟩

end Multiflow.DoubleClique.DoubleStarWitness
