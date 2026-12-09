import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerPair
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice

/-! Restriction of the original near-optimal price is a common tight
price for both actual half-corners. Restoration of the four original
legs uses the same exterior account. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open private exterior old_price from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
open private restrictPin from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
variable (D : FourFork G c v)

abbrev corner_restriction (rho : Pinned G) : Pinned D.network := restrictPin D rho

theorem restricted_port (rho : Pinned G) (k : Fin 2) (b : Bool) :
    (corner_restriction D rho).val (port D k b) = rho.val (D.neighbor (k,b)) := by
  simp [corner_restriction,restrictPin,port]

theorem price_restore (g : Pinned D.network) (z : Site n m) :
    pinnedCost c (D.asRows.replacement g z)=exterior D g +
      (∑ i : FourPorts, (siteDist z (g.val (port D i.1 i.2)) : ℝ))/2 := by
  have total := D.asRows.price_replacement g z
  have star : (D.asRows.starCharge g z : ℝ) = ∑ i : FourPorts, (siteDist z (g.val (port D i.1 i.2)) : ℝ) := by
    unfold ForkRows.starCharge
    push_cast
    rfl
  have chords : (D.asRows.chordCharge g : ℝ) = (fee D g 0 0 : ℝ) + (fee D g 1 1 : ℝ) := by
    unfold ForkRows.chordCharge
    rw [Fin.sum_univ_two,Nat.cast_add]
    rfl
  change 2*pinnedCost c (D.asRows.replacement g z) + _ = 2*pinnedCost D.capacity g + _ at total
  rw [star,chords,old_price] at total
  linarith

theorem restricted_half_corners (rho : Pinned G) (Q : ℝ) (s t b : Terminal n m)
    (original : pinnedCost c rho=Q+1) (atX : rho.val v=natural s)
    (atW : rho.val (D.neighbor (0,false))=natural t) (atI : rho.val (D.neighbor (0,true))=natural s)
    (atJ : rho.val (D.neighbor (1,true))=natural s) (arm : D.neighbor (1,false)=G.terminal b)
    (st : dist s t=2) (sb : dist s b=1) :
    price D (corner_restriction D rho) (biased D (1/2))=Q ∧
    price D (corner_restriction D rho) (otherBias D (1/2))=Q := by
  let f := corner_restriction D rho
  have same : D.asRows.replacement f (natural s)=rho := by
    apply Subtype.ext
    funext x
    by_cases h : x=v
    · subst x
      exact (D.asRows.replacement_at ..).trans atX.symm
    · rw [D.asRows.replacement_off _ _ _ h]
      simp [f,corner_restriction,restrictPin]
  have b0 : rho.val (D.neighbor (1,false))=natural b := arm ▸ rho.property b
  have star : (∑ i : FourPorts, (siteDist (natural s) (f.val (port D i.1 i.2)) : ℝ)) = 6 := by
    rw [Fintype.sum_prod_type]
    have zero : dist s s=0 := by cases s <;> simp [dist]
    norm_num [Fin.sum_univ_two,Fintype.sum_bool,f,restricted_port,atW,atI,atJ,b0,natural_distance,st,sb,zero]
  have restore := price_restore D f (natural s)
  rw [same,original,star] at restore
  have quad : fee D f 0 0=4 ∧ fee D f 0 1=4 ∧ fee D f 1 0=2 ∧ fee D f 1 1=2 := by
    have back (a : Terminal n m) : siteDist (natural a) (natural s)=2*dist s a :=
      (siteDist_symm _ _).trans (natural_distance _ _)
    norm_num [f,fee,restricted_port,atW,atI,atJ,b0,back,st,sb]
  change price D f (capacity D _ _ _ _)=Q ∧ price D f (capacity D _ _ _ _)=Q
  rw [price_account,price_account,quad.1,quad.2.1,quad.2.2.1,quad.2.2.2]
  constructor <;> linarith

end
end Multiflow.DoubleClique.Island.PhysicalCorner
