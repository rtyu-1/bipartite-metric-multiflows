import Multiflow.Center.NeighborLabels.DoubleCliqueVariablePartner
import Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborDeficit
import Multiflow.Center.NeighborLabels.DoubleCliqueABBReceiverEnds

/-! The far endpoint of a shared ABB half may vary between routes.
Choose its partner inside the directed turn estimate, before collecting
the five masses of the original saturated stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed NeighborBounds
open private named_turn namedWeight from Multiflow.Center.NeighborLabels.DoubleCliqueAABNeighborDeficit
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV}
  {E : FourFork B.G B.c w} {t : Terminal n m}

private theorem translate_bound {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (x y u v : Terminal n m) (l r : Fin 4) {C : ℝ}
    (bound : reward u v (pinPair t x y (physicalRole i j l)).1 (pinPair t x y (physicalRole i j l)).2
      (pinPair t x y (physicalRole i j r)).1 (pinPair t x y (physicalRole i j r)).2 ≤ C) :
    4 - (siteDist (natural u) (fill t (barrierRow t x j) (slot l)) : ℝ) -
      siteDist (natural v) (fill t (barrierRow t x j) (slot r)) +
    (4 - (siteDist (natural u) (fill t (barrierRow t y k) (slot l)) : ℝ) -
      siteDist (natural v) (fill t (barrierRow t y k) (slot r))) ≤ C := by
  obtain ⟨al,bl⟩ := physicalPins t x y i j k ij ik jk l
  obtain ⟨ar,br⟩ := physicalPins t x y i j k ij ik jk r
  rw [al,bl,ar,br]
  simp only [natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  unfold reward rd at bound
  linarith only [bound]

/-- Both nonshared deficits are exactly two. In particular this does not
require a common partner for the half-unit paths incident to the shared port. -/
theorem SingleArm.abb_neighbor_exact (T : SingleArm E t) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s b d : Terminal n m)
    (st : dist s t=1) (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (ends : ABBReceivingEnds E F s b d t i) :
    T.deficit F (barrierRow t (W.root j) j)=2 ∧ T.deficit F (barrierRow t (W.root k) k)=2 := by
  let M := mass F (ports E)
  let p := rd t (W.root j)
  let q := rd t (W.root k)
  have fallback := shared_partner_exists F valid sat i half ends.shared_rooted
  have paid := pair_invoice T F (barrierRow t (W.root j) j) (barrierRow t (W.root k) k) valid.1
    i j k ij ik jk 8 (2*q) (2*p) (4-2*p) (4-2*q) (8-2*p-2*q) (by
      intro a mem pos l r lr path
      have e := ends a mem pos l r path
      have two := sat.2 a mem pos
      obtain ⟨c,sc,si,so⟩ := shared_partner_on_turn fallback two lr e.sharedIn e.sharedOut
      obtain ⟨inj,al,sl⟩ := physicalRoles i j l r ij
      obtain ⟨_,ar,sr⟩ := physicalRoles i j r l ij
      apply translate_bound ij ik jk
      exact weighted_turn s c t _ _ _ _ _ _ (fun h => lr (inj h)) (by exact_mod_cast two) sc st
        (fun h => e.armIn (al h)) (fun h => e.armOut (ar h)) (fun h => si (sl h)) (fun h => so (sr h)))
  obtain ⟨_,zero,a₂,h₂,_,_,_,_,_,zmax,low,high⟩ := T.opposite_neighbor_turns F valid sat
    i j k ij ik jk s st half ends.shared_rooted
  change M 0 (ordinaryPort i)=0 at zero
  change M 0 (ordinaryPort k)=1-M 0 (ordinaryPort j) at a₂
  change M (ordinaryPort i) (ordinaryPort k)=1/2-M (ordinaryPort i) (ordinaryPort j) at h₂
  change _ ≤ M 0 (ordinaryPort i)*8 + M 0 (ordinaryPort j)*(2*q) + M 0 (ordinaryPort k)*(2*p) +
    M (ordinaryPort i) (ordinaryPort j)*(4-2*p) + M (ordinaryPort i) (ordinaryPort k)*(4-2*q) +
    M (ordinaryPort j) (ordinaryPort k)*(8-2*p-2*q) at paid
  rw [zero,a₂,h₂,zero_mul,zero_add] at paid
  have names (l : Fin 3) : rd t (W.root l)=1 ∨ rd t (W.root l)=2 := by
    have h := W.table.barrier_distance l (natural (W.root l)) rfl
    rw [siteDist_symm,natural_distance] at h
    have bound (a b : Terminal n m) : dist a b≤2 := by cases a <;> cases b <;> simp [dist] <;> split <;> decide
    rcases (show dist t (W.root l)=1 ∨ dist t (W.root l)=2 by have := bound t (W.root l); omega) with e|e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)
  have sum := paid.trans (invoice p q _ _ _ (names j) (names k) zmax low high)
  have floor (l : Fin 3) : 2 ≤ T.deficit F (barrierRow t (W.root l) l) := by
    have h := (T.deficit_bound F (barrierRow t (W.root l) l) valid sat).1
    rw [W.price l] at h
    simpa using h
  exact ⟨by linarith only [floor j,floor k,sum],by linarith only [floor j,floor k,sum]⟩

/-- Once the other endpoint b of each true-arm path is determined,
both true-arm coefficients sharpen, independently of the shared partner. -/
private theorem named_invoice (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (s t₁ t₂ b x y : Terminal n m) (st : dist s t=1) (tb : dist t b=2)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (ends : ABBReceivingEnds E F s t₁ t₂ t i) (arms : ReceivingArmEnds E F t b) :
    let M := mass F (ports E)
    T.deficit F (barrierRow t x j)+T.deficit F (barrierRow t y k) ≤
    M 0 (ordinaryPort i)*8 + M 0 (ordinaryPort j)*(4-2*rd b y) + M 0 (ordinaryPort k)*(4-2*rd b x) +
    M (ordinaryPort i) (ordinaryPort j)*(4-2*rd t x) + M (ordinaryPort i) (ordinaryPort k)*(4-2*rd t y) +
    M (ordinaryPort j) (ordinaryPort k)*(8-2*rd t x-2*rd t y) := by
  have fallback := shared_partner_exists F valid sat i half ends.shared_rooted
  apply pair_invoice T F _ _ valid.1 i j k ij ik jk
  intro a mem pos l r lr path
  have e := ends a mem pos l r path
  have z := arms a mem pos l r path
  have two := sat.2 a mem pos
  obtain ⟨c,sc,si,so⟩ := shared_partner_on_turn fallback two lr e.sharedIn e.sharedOut
  obtain ⟨inj,al,sl⟩ := physicalRoles i j l r ij
  obtain ⟨_,ar,sr⟩ := physicalRoles i j r l ij
  apply translate_bound ij ik jk
  exact named_turn s c t b _ _ _ _ _ _ (fun h => lr (inj h)) (by exact_mod_cast two) sc st
    (by exact_mod_cast tb) (fun h => z.1 (al h)) (fun h => z.2 (ar h)) (fun h => si (sl h)) (fun h => so (sr h))

/-- If both nonshared ports nominate a third root on the receiving
bank, every admissible turn has combined deficit coefficient zero. -/
theorem SingleArm.abb_neighbor_double_fresh (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s u v b d : Terminal n m)
    (st : dist s t=1) (tb : dist t b=2) (td : dist t d=2) (bd : dist b d=2)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (turns : ABBReceivingEnds E F s u v t i) (arms : ReceivingArmEnds E F t b) :
    T.deficit F (barrierRow t d j) + T.deficit F (barrierRow t d k) ≤ 0 := by
  have paid := named_invoice T F valid sat i j k ij ik jk s u v b d d st tb half turns arms
  obtain ⟨_,zero,_⟩ := T.opposite_neighbor_turns F valid sat i j k ij ik jk s st half turns.shared_rooted
  dsimp only at paid
  norm_num [zero,rd,td,bd] at paid
  exact paid

/-- With just one fresh receiving-bank nomination and a second
opposite-bank nomination, the turn polytope bounds the total by three. -/
theorem SingleArm.abb_neighbor_mixed_fresh (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s u v b d x : Terminal n m)
    (st : dist s t=1) (tb : dist t b=2) (td : dist t d=2) (bd : dist b d=2)
    (tx : dist t x=1) (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (turns : ABBReceivingEnds E F s u v t i) (arms : ReceivingArmEnds E F t b) :
    T.deficit F (barrierRow t d j) + T.deficit F (barrierRow t x k) ≤ 3 := by
  have paid := named_invoice T F valid sat i j k ij ik jk s u v b d x st tb half turns arms
  obtain ⟨_,zero,_,hk,_,_,hpos,_,_,_,_,high⟩ := T.opposite_neighbor_turns F valid sat
    i j k ij ik jk s st half turns.shared_rooted
  have bx := across t b x tb tx
  have q : rd t x=1 := by exact_mod_cast tx
  have p : rd t d=2 := by exact_mod_cast td
  have d' : rd b d=2 := by exact_mod_cast bd
  dsimp only at paid
  rw [zero,hk,bx,q,p,d'] at paid
  linarith only [paid,hpos,high]

end
end Karzanov.DoubleClique.Island.ExteriorPrice
