import Multiflow.Center.NeighborLabels.DoubleCliqueABBInactiveReceiver
import Multiflow.Center.TerminalArms.DoubleCliqueDoubleReceiverTurns
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTightBill

/-! On an inactive ABB half, each bank supplies a quarter. A double-arm
blocker can charge only the quarter with its own rooted endpoint. Equality
then forces every slack exterior edge to have zero length. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice.DoubleReceiver
noncomputable section
open CenterSplit SplitMetric PriceFour.Mixed
open private route_paid fee fee_turn fee_bill lengths from Multiflow.Center.TerminalArms.DoubleCliqueDoubleReceiverTurns
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private exterior_support from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTightBill
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w}

/-- The shared blocker label is one of the two rooted ends and the
exterior of this same pin is tight on the original stock. -/
theorem inactive_pin_tight (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (s c b d x y a : Terminal n m) (sb : dist s b=1) (xa : dist x a=2) (ya : dist y a=2)
    (tx : (ports E).neighbor 0=B.G.terminal x) (ty : (ports E).neighbor 1=B.G.terminal y)
    (half : load F ((ports E).edge 2)=1/2) (ends : ABBInactiveReceivingEnds E F s c b d 2)
    (src : bill F (fun p => if p.uses ((ports E).edge 2) && decide (terminalBlue p.src=terminalBlue s) then 1 else 0)=1/4)
    (opp : bill F (fun p => if p.uses ((ports E).edge 2) && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0)=1/4)
    (g : Pinned B.G) (pinH : g.val ((ports E).neighbor 2)=natural a)
    (pinO : g.val ((ports E).neighbor 3)=natural a)
    (gap : outsideCharge E g + 6 ≤ 2*terminalCeiling B.G B.c) :
    (a=s ∨ a=b) ∧ ∀ e, load F e < B.c e → toll (ports E) g.val e=0 := by
  let P := ports E
  let same (p : Route B.G) : ℝ := if p.uses (P.edge 2) && decide (terminalBlue p.src=terminalBlue s) then 1 else 0
  let other (p : Route B.G) : ℝ := if p.uses (P.edge 2) && decide (terminalBlue p.src≠terminalBlue s) then 1 else 0
  let tag : Route B.G → ℝ := if a=s then same else if a=b then other else fun _ => 0
  let sel (p : Route B.G) := if terminalBlue p.src=terminalBlue s then s else b
  let cost := exteriorLength P g.val
  let pay (p : Route B.G) := fee (mark P p)
  let reward (p : Route B.G) := 2*(dist p.src p.dst : ℝ)
  have diff : terminalBlue b ≠ terminalBlue s := by cases s <;> cases b <;> simp_all [terminalBlue,dist] <;> split at sb <;> contradiction
  have ne : b≠s := fun h => diff (congrArg terminalBlue h)
  have budget : bill F tag ≤ 1/4 := by
    by_cases h : a=s
    · simpa only [tag,if_pos h] using (show bill F same ≤ 1/4 from src.le)
    · by_cases k : a=b
      · simpa only [tag,if_neg h,if_pos k] using (show bill F other ≤ 1/4 from opp.le)
      · simp [tag,h,k,bill_const]
  have paid := bill_mono_on F valid.1 reward (fun p => cost p + pay p + tag p*4) (by
    intro z mem pos
    let p := z.1
    change reward p ≤ cost p + pay p + tag p*4
    have two : dist p.src p.dst=2 := sat.2 z mem pos
    have bankEnds := ((distance_class _ _).mp two).2
    by_cases hit : p.uses (P.edge 2)=true ∧ sel p=a
    · have tagOne : tag p=1 := by
        by_cases h : terminalBlue p.src=terminalBlue s
        · have u : a=s := (show sel p=a from hit.2).symm.trans (if_pos h)
          simp [tag,u,same,hit.1,h]
        · have u : a=b := (show sel p=a from hit.2).symm.trans (if_neg h)
          simp [tag,u,ne,other,hit.1,h]
      rcases decompose P (covers_ports E B.one) p.steps p.walksTo p.simple (E.ordinary _).symm (E.ordinary _).symm with out|⟨l,r,lr,⟨T⟩⟩
      · exact (out _ (List.contains_iff_mem.mp hit.1) ⟨2,rfl⟩).elim
      have used := use_iff (E.arm.injective.comp slot_bijective.1) p T
      have sh := ((used 2).1 hit.1).imp Eq.symm Eq.symm
      have fe : pay p=0 := (fee_turn _ l r lr used).trans (if_pos sh)
      have lo : _ ≤ cost p := lengths P g p T
      rw [tagOne,fe,show reward p=4 by norm_num [reward,two]]
      linarith only [lo,d_nonneg (natural p.src) (g.val (P.neighbor l)),d_nonneg (natural p.dst) (g.val (P.neighbor r))]
    · have old : reward p ≤ cost p + pay p := by
        apply route_paid p two x y a xa ya tx ty g pinH pinO
        intro l r T sh
        have used := use_iff (E.arm.injective.comp slot_bijective.1) p T
        have hu : p.uses (P.edge 2)=true := (used 2).2 (sh.imp Eq.symm Eq.symm)
        refine ⟨sel p,fun eq => hit ⟨hu,eq⟩,?_,?_⟩
        · intro hl
          rcases (ends z mem pos l r T).sharedIn hl with ⟨hs,_⟩|⟨hb,_⟩
          · change p.src=s at hs
            simp [sel,hs]
          · change p.src=b at hb
            simp [sel,hb,diff]
        · intro hr
          rcases (ends z mem pos l r T).sharedOut hr with ⟨_,hs⟩|⟨_,hb⟩
          · change p.dst=s at hs
            simp [sel,hs,bankEnds.trans (congrArg terminalBlue hs)]
          · change p.dst=b at hb
            have outside : terminalBlue p.src≠terminalBlue s := by rw [bankEnds,hb]; exact diff
            simp [sel,hb,outside]
      have nonneg : 0≤tag p := by
        by_cases u : a=s
        · rw [show tag=same from if_pos u]
          unfold same
          split <;> norm_num
        · by_cases v : a=b
          · rw [show tag=other by simp only [tag,if_neg u,if_pos v]]
            unfold other
            split <;> norm_num
          · simp only [tag,if_neg u,if_neg v,le_refl]
      linarith only [old,nonneg])
  have cap (i : Fin 4) : load F (P.edge i) ≤ 1 := by simpa [B.one] using valid.2 (P.edge i)
  have top : bill F reward = 2*terminalCeiling B.G B.c := (bill_reward F).trans (congrArg (2*·) ((ceiling_iff_saturated valid).mpr sat))
  have exterior : bill F cost ≤ outsideCharge E g := exterior_paid E g F valid
  have total := fee_bill (E:=E) F
  change bill F pay = _ at total
  rw [bill_add,bill_add,bill_mul,top,total,half] at paid
  have tight : bill F cost = outsideCharge E g := le_antisymm exterior (by
    linarith only [paid,gap,budget,cap 0,cap 1,cap 3])
  refine ⟨?_,exterior_support E g F valid tight⟩
  by_cases h : a=s
  · exact Or.inl h
  by_cases k : a=b
  · exact Or.inr k
  have zero : bill F tag=0 := by simp [tag,h,k,bill_const]
  exfalso
  linarith only [paid,exterior,gap,zero,cap 0,cap 1,cap 3]

end
end Karzanov.DoubleClique.Island.ExteriorPrice.DoubleReceiver
