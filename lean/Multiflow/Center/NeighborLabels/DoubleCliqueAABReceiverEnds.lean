import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver

/-! On a two-active AAB corner the third, opposite nomination is also
tight on the same stock. It determines the other endpoint of every path
on the receiving terminal arm when its label differs from the nomination. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private opposite_sharp from Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
open private slot_ordinary from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private ends_at_four from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

def ReceivingArmEnds (E : FourFork B.G B.c w) (F : Stock B.G) (t b : Terminal n m) : Prop :=
  ∀ a∈F, 0<a.2 → ∀ (l r : Fin 4),
    Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=0 → a.1.src=t ∧ a.1.dst=b) ∧ (r=0 → a.1.src=b ∧ a.1.dst=t)

/-- The inactive sharp witness fixes both directed receiving-arm ends on
any saturated stock satisfying the three near half-capacity bounds. -/
theorem SingleArm.aab_receiver_arm_ends (S : SingleArm D s) (R : SingleArm E t)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ l, load F (D.arm (port l))≤1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (across : D.neighbor (port i)=w)
    (b : Terminal n m) (sb : dist s b=1) (cross : dist s t=1) (bt : b≠t)
    (sharp_k : S.price (barrierRow s b k) = -2) : ReceivingArmEnds E F t b := by
  let f := restoredPin S (barrierRow s b k) (natural s)
  obtain ⟨_,_,geodesic⟩ := opposite_sharp S F valid sat caps k i j ik.symm jk.symm ij b sb sharp_k
  have pin := S.restored_neighbor (barrierRow s b k) (natural s) i
  change f.val (D.neighbor (slot (ordinaryPort i))) = _ at pin
  rw [slot_ordinary,across] at pin
  have center : f.val (ports E).center = natural b := by simpa only [barrierRow,barrier,if_neg ik.symm] using pin
  have arm : f.val ((ports E).neighbor 0) = natural t := (congrArg f.val R.root).trans (f.property t)
  have dist_bt : dist b t=2 := by
    cases s <;> cases b <;> cases t <;> simp_all [dist] <;> split_ifs at * <;> simp_all
  have four : d (natural b) (natural t) = 4 := by norm_num [d,natural_distance,dist_bt]
  intro a ha pos l r turn
  have h := ends_at_four (ports E) f a.1 turn (geodesic a ha pos) _ _ center arm four
  exact ⟨fun hl => ⟨PriceFour.roots_equal (h.1 hl).1,PriceFour.roots_equal (h.1 hl).2⟩,
    fun hr => ⟨PriceFour.roots_equal (h.2 hr).2,PriceFour.roots_equal (h.2 hr).1⟩⟩

/-- The shared half and both endpoint restrictions hold together for one
stock obtained from the AAB corner. -/
theorem SingleArm.aab_receiver (S : SingleArm D s) (R : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j k h : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) (c b : Terminal n m)
    (same : dist s c=2) (sb : dist s b=1) (cross : dist s t=1) (bt : b≠t)
    (sharp_i : S.price (barrierRow s c i) = -2) (sharp_j : S.price (barrierRow s c j) = -2)
    (sharp_k : S.price (barrierRow s b k) = -2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ l, load F (D.arm (port l)) ≤ 1/2) ∧ load F ((ports E).edge (ordinaryPort h))=1/2 ∧
      ReceivingTurnEnds E F s c t h ∧ ReceivingArmEnds E F t b := by
  obtain ⟨F,valid,sat,caps,half,ends⟩ := S.two_active_receiver R hn hm dual i j k h ij ik jk across back c same sharp_i sharp_j
  exact ⟨F,valid,sat,caps,half,ends,S.aab_receiver_arm_ends R F valid sat caps i j k ij ik jk across b sb cross bt sharp_k⟩

end
end Karzanov.DoubleClique.Island.ExteriorPrice
