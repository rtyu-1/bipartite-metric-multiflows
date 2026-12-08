import Multiflow.Center.NeighborLabels.DoubleCliqueABBReceiverEnds
import Multiflow.Center.NeighborLabels.DoubleCliqueABBActiveExact

/-! Terminal-arm endpoints at a same-bank receiver of an ABB star.
Bypassing paths use the tight active pin. At a near turn, the only
ordinary transit has the two opposite-bank nominations as its ends. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private edge from Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private slot_ordinary from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private ends_at_four from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

private theorem near_turn (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (caps : ∀ q, load F (D.arm (port q)) ≤ 1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) (a : Route B.G × ℝ) (ha : a∈F) (pos : 0<a.2)
    (l r : Fin 4) (lr : l≠r) (near : Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r) :
    (a.1.src=s ∨ a.1.dst=s) ∨ (a.1.src=b ∧ a.1.dst=d) ∨ (a.1.src=d ∧ a.1.dst=b) := by
  have turns := (S.abb_positive_turns F valid sat caps i j k ij ik jk b d sb sd bj dk).2 a ha pos
  have uses := use_iff (D.arm.injective.comp slot_bijective.1) a.1 near
  have terminal (used : a.1.uses (D.arm (0,false)) = true) : a.1.src=s ∨ a.1.dst=s :=
    (end_of_used_arm a.1 (S.root ▸ D.joined (0,false)) used).imp Eq.symm Eq.symm
  have classes := (by decide +kernel : ∀ (i j k : Fin 3) (l r : Fin 4), i≠j → i≠k → j≠k → l≠r →
    (0=l ∨ 0=r) ∨ (ordinaryPort i=l ∨ ordinaryPort i=r) ∨
    (l=ordinaryPort j ∧ r=ordinaryPort k) ∨ (l=ordinaryPort k ∧ r=ordinaryPort j)) i j k l r ij ik jk lr
  rcases classes with arm | active | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (terminal ((uses 0).mpr arm))
  · have hit : a.1.uses (D.arm (port i)) = true := by simpa [mark,edge] using (uses (ordinaryPort i)).mpr active
    exact Or.inl (terminal (turns.1 hit))
  · exact Or.inr (Or.inr (turns.2.1 near))
  · exact Or.inr (Or.inl (turns.2.2 near))

/-- Given bypass tightness at the active pin, the full receiving terminal
arm joins the two actual roots in the original saturated stock. -/
theorem SingleArm.abb_same_bank_arm_ends_of_bypass (S : SingleArm D s) (R : SingleArm E t)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ q, load F (D.arm (port q)) ≤ 1/2) (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (c b d : Terminal n m) (sb : dist s b=1) (sd : dist s d=1)
    (st : dist s t=2) (bj : S.price (barrierRow s b j) = -2) (dk : S.price (barrierRow s d k) = -2)
    (ends : ABBReceivingEnds E F s b d t h) (bypass : ∀ a ∈ F, 0<a.2 → Outside (ports D) a.1.steps →
      pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1 = (dist a.1.src a.1.dst : ℝ)) :
    ReceivingArmEnds E F t s := by
  let f := restoredPin S (barrierRow s c i) (natural s)
  have pin := S.restored_neighbor (barrierRow s c i) (natural s) i
  change f.val (D.neighbor (slot (ordinaryPort i))) = _ at pin
  rw [slot_ordinary,across] at pin
  have center : f.val (ports E).center = natural s := by simpa [barrierRow,barrier] using pin
  have arm : f.val ((ports E).neighbor 0) = natural t := (congrArg f.val R.root).trans (f.property t)
  have four : SplitMetric.d (natural s) (natural t) = 4 := by simp [SplitMetric.d,natural_distance,st]
  have ts : t≠s := by rintro rfl; cases t <;> simp [dist] at st
  have tb : t≠b := by rintro rfl; omega
  have td : t≠d := by rintro rfl; omega
  intro a ha pos l r turn
  rcases decompose (ports D) (covers_ports D B.one) a.1.steps a.1.walksTo a.1.simple
    (D.ordinary _).symm (D.ordinary _).symm with off | ⟨x,y,xy,⟨near⟩⟩
  · have endp := ends_at_four (ports E) f a.1 turn (bypass a ha pos off) _ _ center arm four
    exact ⟨fun hl => ⟨PriceFour.roots_equal (endp.1 hl).1,PriceFour.roots_equal (endp.1 hl).2⟩,
      fun hr => ⟨PriceFour.roots_equal (endp.2 hr).2,PriceFour.roots_equal (endp.2 hr).1⟩⟩
  · have atNear := near_turn S F valid sat caps i j k ij ik jk b d sb sd bj dk a ha pos x y xy near
    have far := ends a ha pos l r turn
    have along (hit : a.1.src=t ∨ a.1.dst=t) : a.1.src=s ∨ a.1.dst=s := by
      rcases atNear with ok | ⟨b₁,d₂⟩ | ⟨d₁,b₂⟩
      · exact ok
      · exact (hit.elim (fun e => tb (e.symm.trans b₁)) (fun e => td (e.symm.trans d₂))).elim
      · exact (hit.elim (fun e => td (e.symm.trans d₁)) (fun e => tb (e.symm.trans b₂))).elim
    constructor
    · intro hl
      have u := far.armIn hl
      exact ⟨u,(along (Or.inl u)).resolve_left (fun e => ts (u.symm.trans e))⟩
    · intro hr
      have z := far.armOut hr
      exact ⟨(along (Or.inr z)).resolve_right (fun e => ts (z.symm.trans e)),z⟩

/-- On the all-half ABB stock, every positive route on a distinct
same-bank receiving root's terminal arm has the source root at its other end. -/
theorem SingleArm.abb_same_bank_arm_ends (S : SingleArm D s) (R : SingleArm E t)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ q, load F (D.arm (port q)) ≤ 1/2) (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (c b d : Terminal n m) (sb : dist s b=1) (sd : dist s d=1)
    (st : dist s t=2) (ci : S.price (barrierRow s c i) = -2) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) (ends : ABBReceivingEnds E F s b d t h) : ReceivingArmEnds E F t s :=
  S.abb_same_bank_arm_ends_of_bypass R F valid sat caps i j k h ij ik jk across c b d sb sd st bj dk ends
    (S.abb_active_exact F valid sat caps i j k ij ik jk c b d sb sd ci bj dk).2

end
end Karzanov.DoubleClique.Island.ExteriorPrice
