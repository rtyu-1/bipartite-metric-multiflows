import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborDeficit
import Multiflow.Center.NeighborLabels.DoubleCliqueAABReceiverEnds

/-! The named far endpoint at the receiving terminal arm sharpens the two
split-witness invoices for a corner originating at an AAB site. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed NeighborBounds
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV}
  {E : FourFork B.G B.c w} {t : Terminal n m}

private def namedWeight (t b x y : Terminal n m) : Fin 4 → Fin 4 → ℝ :=
  turnTable 8 (4-2*rd b y) (4-2*rd b x) (4-2*rd t x) (4-2*rd t y) (8-2*rd t x-2*rd t y)

private theorem named_turn (s c t b x y u v : Terminal n m) (l r : Fin 4) (lr : l≠r)
    (two : rd u v=2) (sc : dist s c=2) (st : dist s t=1) (tb : rd t b=2)
    (aIn : l=0 → u=t ∧ v=b) (aOut : r=0 → u=b ∧ v=t)
    (shIn : l=1 → u=s ∧ v=c) (shOut : r=1 → u=c ∧ v=s) :
    reward u v (pinPair t x y l).1 (pinPair t x y l).2
      (pinPair t x y r).1 (pinPair t x y r).2 ≤ namedWeight t b x y l r := by
  have base := weighted_turn s c t x y u v l r lr two sc st (fun h => (aIn h).1)
    (fun h => (aOut h).2) shIn shOut
  have bt : rd b t=2 := (sym b t).trans tb
  have L : reward t b t t t y ≤ 4-2*rd b y := by simp [reward,zero,bt]; ring_nf; rfl
  have R : reward t b t t x t ≤ 4-2*rd b x := by simp [reward,zero,bt]; ring_nf; rfl
  by_cases h : (l=0 ∧ r=2) ∨ (r=0 ∧ l=2)
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨eu,ev⟩ := aIn rfl; subst u v; exact L
    · obtain ⟨eu,ev⟩ := aOut rfl; subst u v; rw [reverse]; exact L
  by_cases g : (l=0 ∧ r=3) ∨ (r=0 ∧ l=3)
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨eu,ev⟩ := aIn rfl; subst u v; exact R
    · obtain ⟨eu,ev⟩ := aOut rfl; subst u v; rw [reverse]; exact R
  simpa only [turnWeight,namedWeight,turnTable,if_neg h,if_neg g] using base

/-- The two terminal turns use the known pair t,b, while the three
transit coefficients remain those of the unrestricted receiver invoice. -/
private theorem invoice_named (T : SingleArm E t) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (s c b x y : Terminal n m) (sc : dist s c=2) (st : dist s t=1) (tb : dist t b=2)
    (turns : ReceivingTurnEnds E F s c t i) (arms : ReceivingArmEnds E F t b) :
    let M := mass F (ports E)
    T.deficit F (barrierRow t x j) + T.deficit F (barrierRow t y k) ≤
    M 0 (ordinaryPort i)*8 + M 0 (ordinaryPort j)*(4-2*rd b y) + M 0 (ordinaryPort k)*(4-2*rd b x) +
    M (ordinaryPort i) (ordinaryPort j)*(4-2*rd t x) + M (ordinaryPort i) (ordinaryPort k)*(4-2*rd t y) +
    M (ordinaryPort j) (ordinaryPort k)*(8-2*rd t x-2*rd t y) := by
  apply pair_invoice T F _ _ valid.1 i j k ij ik jk
  intro a ha pos l r lr path
  have d := turns a ha pos l r path
  have e := arms a ha pos l r path
  obtain ⟨inj,aa,ss⟩ := physicalRoles i j l r ij
  obtain ⟨_,ar,sr⟩ := physicalRoles i j r l ij
  have bound := named_turn s c t b x y a.1.src a.1.dst (physicalRole i j l) (physicalRole i j r)
    (fun eq => lr (inj eq)) (by exact_mod_cast sat.2 a ha pos) sc st (by exact_mod_cast tb)
    (fun h => e.1 (aa h)) (fun h => e.2 (ar h)) (fun h => d.sharedIn (ss h)) (fun h => d.sharedOut (sr h))
  obtain ⟨a₁,b₁⟩ := physicalPins t x y i j k ij ik jk l
  obtain ⟨a₂,b₂⟩ := physicalPins t x y i j k ij ik jk r
  rw [a₁,b₁,a₂,b₂]
  simp only [natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  unfold reward namedWeight rd at bound
  linarith only [bound]

/-- If both nonshared ports nominate a third root on the receiving
bank, every admissible turn has combined deficit coefficient zero. -/
theorem SingleArm.aab_neighbor_double_fresh (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s c b d : Terminal n m)
    (sc : dist s c=2) (st : dist s t=1) (tb : dist t b=2) (td : dist t d=2) (bd : dist b d=2)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (turns : ReceivingTurnEnds E F s c t i) (arms : ReceivingArmEnds E F t b) :
    T.deficit F (barrierRow t d j) + T.deficit F (barrierRow t d k) ≤ 0 := by
  have paid := invoice_named T F valid sat i j k ij ik jk s c b d d sc st tb turns arms
  obtain ⟨_,zero,_⟩ := T.opposite_neighbor_turns F valid sat i j k ij ik jk s st half turns.shared_rooted
  dsimp only at paid
  norm_num [zero,rd,td,bd] at paid
  exact paid

/-- With just one fresh receiving-bank nomination and a second
opposite-bank nomination, the turn polytope bounds the total by three. -/
theorem SingleArm.aab_neighbor_mixed_fresh (T : SingleArm E t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s c b d x : Terminal n m)
    (sc : dist s c=2) (st : dist s t=1) (tb : dist t b=2) (td : dist t d=2) (bd : dist b d=2)
    (tx : dist t x=1) (half : load F ((ports E).edge (ordinaryPort i))=1/2)
    (turns : ReceivingTurnEnds E F s c t i) (arms : ReceivingArmEnds E F t b) :
    T.deficit F (barrierRow t d j) + T.deficit F (barrierRow t x k) ≤ 3 := by
  have paid := invoice_named T F valid sat i j k ij ik jk s c b d x sc st tb turns arms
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
