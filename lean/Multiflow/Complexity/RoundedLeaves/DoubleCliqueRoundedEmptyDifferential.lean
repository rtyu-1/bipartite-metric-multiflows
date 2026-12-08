import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedComponentReadFees
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLocalCases
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeFeeInputs

/-! The local work counter is changed at midpoint and canonical label
instructions and at the gate or untagged-rich callbacks selected by a bridge. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder LiveCore RoundedMidpointLeaf
open AlgorithmArithmeticSparse UnitCleanup
open private gate from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
open private dims3 reduced midpoint midpointSite canonicalSites richSite richSites from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare

private theorem positive_fee {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}
    (x y : Work (ForkGridPhase.Answer G c 2)) (w : ℕ) (a : y.value=x.value) (b : y.ops=x.ops+w) :
    (CompressedEmpty.positiveRows y).value=(CompressedEmpty.positiveRows x).value ∧
    (CompressedEmpty.positiveRows y).ops=(CompressedEmpty.positiveRows x).ops+w := by
  cases x; cases y
  dsimp at a b
  subst_vars
  exact ⟨rfl,by dsimp only [CompressedEmpty.positiveRows]; ac_rfl⟩

private def Tracks {n m : ℕ} {α : Type} (marked real : BridgeCallbackVisits.Receipt n m α) (fee : ℕ) :=
  marked.actual.value=real.actual.value ∧ marked.actual.ops=real.actual.ops+fee ∧ marked.calls=real.calls

private theorem recover_tracks {n m : ℕ} {α β : Type} (marked real : BridgeCallbackVisits.Receipt n m α)
    (fee : ℕ) (h : Tracks marked real fee) (back : α → β) (before : ℕ) (after : α→ℕ) :
    Tracks (marked.recover back before after) (real.recover back before after) fee := by
  refine ⟨congrArg back h.1,?_,by simpa only [BridgeCallbackVisits.Receipt.recover_calls] using h.2.2⟩
  change before+marked.actual.ops+after marked.actual.value=before+real.actual.ops+after real.actual.value+_
  rw [h.1,h.2.1]
  ac_rfl

private theorem quiet_tracks {n m : ℕ} {α : Type} (x y : Work α) (before fee : ℕ)
    (a : x.value=y.value) (b : x.ops=y.ops+fee) :
    Tracks (BridgeCallbackVisits.Receipt.quiet (n:=n) (m:=m) ⟨x.value,before+x.ops⟩)
      (.quiet ⟨y.value,before+y.ops⟩) fee :=
  ⟨a,by change before+x.ops=before+y.ops+fee; rw [b,Nat.add_assoc],by simp⟩

section
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    {p : Invocation root N (f+1)} (x : Component (@centers) p)

private def bridgeMark (cut : BridgeBatchSearch.Cut (reduced x).graph) (fee : ReadFee) :
    BridgeCallbackVisits.Call (reduced x).red (reduced x).blue → ℕ
  | .gate role t => amount (@fee) (gate x cut role t)
  | .child _ _ => 0
  | .rich role =>
    let T := reduced x
    let first := first (scores (G:=T.graph) x.leaf.capacity cut.edge cut.side).value
    let side := if role then !first else first
    RoundedBridge.selectedRichFee (G:=T.graph) ((by decide : 0<3).trans_le (dims3 x).1)
      ((by decide : 0<3).trans_le (dims3 x).2) x.leaf.capacity cut side (fun {_} => fee)

private noncomputable def callSites (cut : BridgeBatchSearch.Cut (reduced x).graph) :
    BridgeCallbackVisits.Call (reduced x).red (reduced x).blue → List (PriceSite p.frame)
  | .gate role t => [gate x cut role t]
  | .rich role => (richSites x cut role).flatMap SquareSite.prices
  | .child _ _ => []

private theorem bridge_mark (cut : BridgeBatchSearch.Cut (reduced x).graph) (fee : ReadFee)
    (event : BridgeCallbackVisits.Call (reduced x).red (reduced x).blue) :
    bridgeMark x cut (@fee) event =
    ((callSites x cut event).map (amount (@fee))).sum := by
  unfold callSites
  cases event with
  | gate role t => simp [bridgeMark]
  | child => simp [bridgeMark]
  | rich role =>
    simp only [bridgeMark,richSites,RoundedBridge.selectedRichFee]
    generalize BridgeBankLedger.firstPair _ = pair
    cases pair with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a|a,b|b⟩ <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_nil,List.sum_nil,
      rich_charge,RoundedRichBridge.pairCharge]

private def localBill (empty : x.data.cut=[]) (fee : ReadFee) : ℕ :=
  if hit : (midpoint x).value.hit then ((midpointSite x).prices.map (amount (@fee))).sum else
    match found : (BridgeBatchSearch.run (reduced x).graph).hit with
    | some _ => 0
    | none => (((canonicalSites x empty (Bool.eq_false_iff.mpr hit) found).flatMap SquareSite.prices).map (amount (@fee))).sum

private def lower (next : FrameContinuation root N f) (s : ℕ) (smaller : s<score x.leaf.graph x.leaf.capacity) (q : ℕ) : RoundedBridge.Solver s q :=
  bridgeNext (parent:=p.frame) p.short p.room p.history (@next)
    s (smaller.trans_le (x.price.trans (endpoint (@centers) p).cheaper)) q

private noncomputable def emptyReceipt (next : FrameContinuation root N f) (empty : x.data.cut=[]) (fee : ReadFee) :=
  emptyRowsWithCalls (@centers) p.frame.largeRed p.frame.largeBlue x.leaf.price x.data
    x.noDirect x.reach empty (lower x (@next)) (fun {_} => fee)

set_option maxHeartbeats 1600000 in
private theorem empty_receipt_tracks (nextFrame : FrameContinuation root N f) (empty : x.data.cut=[]) (fee : ReadFee) :
    Tracks (emptyReceipt x (@nextFrame) empty (@fee)) (emptyReceipt x (@nextFrame) empty (fun _ _ => 0)) (localBill x empty (@fee)) := by
  let T := reduced x
  let lo := dims3 x
  let d := T.emptyInput (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega)
    ((by decide : 2≤3).trans lo.1) ((by decide : 2≤3).trans lo.2) x.data empty
  have reach : ActiveEmptySolve.Reach T.graph x.leaf.capacity := fun u v hu hv =>
    T.compactReach u v (x.reach _ _ ((T.ordinary _).mp hu) ((T.ordinary _).mp hv))
  let next : ∀s,s<score T.graph x.leaf.capacity → ∀q,RoundedBridge.Solver s q :=
    fun s less q => lower x (@nextFrame) s (less.trans_eq (T.physicalScore x.leaf.capacity)) q
  let solve (theta : AnySquareFee) := localRowsWithCalls (@centers) lo.1 lo.2 x.leaf.price d
    (T.noDirect x.noDirect) reach rfl next (@theta)
  have inner : Tracks (solve (fun {_} => fee)) (solve (fun {_} _ _ => 0)) (localBill x empty (@fee)) := by
    let s := midpoint x
    by_cases hit : s.value.hit=true
    · have eu : InnerEuler T.graph x.leaf.capacity := fun v hv => by rw [d.normal.2 v hv]; decide
      let item := fun (theta : SquareFee 2) => RoundedMidpointLeaf.solveHit (G:=T.graph) ((by decide : 0<3).trans_le lo.1)
        ((by decide : 0<3).trans_le lo.2) x.leaf.capacity d.normal.1 eu x.leaf.price d.attained (T.noDirect x.noDirect) s.value hit theta
      let value := RoundedMidpointLeaf.hit_fee (G:=T.graph) ((by decide : 0<3).trans_le lo.1) ((by decide : 0<3).trans_le lo.2)
        x.leaf.capacity d.normal.1 eu x.leaf.price d.attained (T.noDirect x.noDirect) s.value hit fee
      have formatted := positive_fee (item (fun _ _ => 0)) (item fee) _ value.1 value.2
      dsimp only [solve]
      rw [local_midpoint _ _ _ _ _ _ _ _ _ hit,local_midpoint _ _ _ _ _ _ _ _ _ hit]
      rw [show localBill x empty (@fee)=((midpointSite x).prices.map (amount (@fee))).sum by
        simp only [localBill,dif_pos (show (midpoint x).value.hit=true from hit)]]
      rw [square_prices]
      exact quiet_tracks _ _ _ _ formatted.1 formatted.2
    · have nope := Bool.eq_false_iff.mpr hit
      let scan := BridgeBatchSearch.run T.graph
      cases found : scan.hit with
      | none =>
        obtain ⟨eu,both⟩ := RoundedCanonicalLeaf.closed_fee (by have := lo.1; omega) (by have := lo.2; omega)
          (centers lo.1 lo.2) x.leaf.price d (T.noDirect x.noDirect) reach rfl (s.value.same.symm.trans nope)
          (scan.miss found) (fun {_} => fee)
        have formatted := positive_fee _ _ _ both.1 both.2
        have bill := canonical_charge x empty nope found (@fee) eu
        dsimp only [solve]
        rw [local_canonical _ _ _ _ _ _ _ _ _ nope found,local_canonical _ _ _ _ _ _ _ _ _ nope found]
        have billEq : localBill x empty (@fee)=
            (((canonicalSites x empty nope found).flatMap SquareSite.prices).map (amount (@fee))).sum := by
          simp only [localBill,dif_neg (show ¬(midpoint x).value.hit=true from hit)]
          split
          · rename_i eq; cases eq.symm.trans found
          · rfl
        rw [billEq,bill]
        exact quiet_tracks _ _ _ _ formatted.1 formatted.2
      | some cut =>
        have billEq : localBill x empty (@fee)=0 := by
          simp only [localBill,dif_neg (show ¬(midpoint x).value.hit=true from hit)]
          split
          · rfl
          · rename_i eq; cases eq.symm.trans found
        rw [billEq]
        dsimp only [solve]
        rw [local_bridge_fee _ _ _ _ _ _ _ _ _ nope cut found]
        exact ⟨rfl,(Nat.add_zero _).symm,rfl⟩
  exact recover_tracks _ _ _ inner _ _ _

noncomputable def emptyObserver (next : FrameContinuation root N f) (empty : x.data.cut=[]) (fee : ReadFee) :=
  let r := emptyReceipt x (@next) empty (@fee)
  match (BridgeBatchSearch.run (reduced x).graph).hit with
  | some cut => r.observed (bridgeMark x cut (@fee))
  | none => r.actual

private theorem bridge_sum (cut : BridgeBatchSearch.Cut (reduced x).graph) (fee : ReadFee)
    (events : List (BridgeCallbackVisits.Call (reduced x).red (reduced x).blue)) :
    (events.map (bridgeMark x cut (@fee))).sum =
      ((events.flatMap (callSites x cut)).map (amount (@fee))).sum := by
  induction events with
  | nil => rfl
  | cons event rest ih => simp only [List.flatMap_cons,List.map_cons,List.map_append,List.sum_cons,
      List.sum_append,bridge_mark,ih]

/-- Changing the pricing reports of a selected empty component charges
only its actual midpoint, canonical banks, or ordered bridge callbacks.
The selected bridge can perform multiple rejected gate comparisons. -/
theorem empty_fee (empty : x.data.cut=[]) (fee : ReadFee) :
    let next := @continuation root N f (@centers)
    let raw := emptyReceipt x (@next) empty (fun _ _ => 0)
    let metered := emptyObserver x (@next) empty (@fee)
    metered.value=raw.actual.value ∧ metered.ops=raw.actual.ops+((pricesAt p x).map (amount (@fee))).sum := by
  let next := @continuation root N f (@centers)
  let real := emptyReceipt x (@next) empty (fun _ _ => 0)
  let tagged := emptyReceipt x (@next) empty (@fee)
  have diff := empty_receipt_tracks x (@next) empty (@fee)
  have same : tagged.actual.value=real.actual.value := diff.1
  have cost : tagged.actual.ops=real.actual.ops+localBill x empty (@fee) := diff.2.1
  have calls : tagged.calls=componentCalls (@centers) p x empty := diff.2.2
  by_cases hit : (midpoint x).value.hit=true
  · have short : componentCalls (@centers) p x empty=[] := by
      dsimp only [componentCalls,emptyRowsWithCalls]
      rw [BridgeCallbackVisits.Receipt.recover_calls]
      dsimp only [midpoint,reduced] at hit
      simp only [localRowsWithCalls,dif_pos hit,BridgeCallbackVisits.Receipt.quiet_calls]
    have pay : ((pricesAt p x).map (amount (@fee))).sum=localBill x empty (@fee) := by
      simp only [pricesAt,dif_pos empty,dif_pos hit,localBill]
    rw [pay]
    unfold emptyObserver
    split
    · rename_i cut branch
      have observed := tagged.agrees (bridgeMark x cut (@fee))
      refine ⟨observed.1.trans same,?_⟩
      simpa only [calls,short,List.map_nil,List.sum_nil,Nat.add_zero,cost] using observed.2
    · exact ⟨same,cost⟩
  · unfold emptyObserver
    split
    · rename_i cut branch
      have observed := tagged.agrees (bridgeMark x cut (@fee))
      refine ⟨observed.1.trans same,?_⟩
      have selected : localBill x empty (@fee)=0 := by
        simp only [localBill,dif_neg hit]
        split <;> simp_all
      have fees : ((pricesAt p x).map (amount (@fee))).sum=
          ((componentCalls (@centers) p x empty).map (bridgeMark x cut (@fee))).sum := by
        rw [bridge_sum]
        simp only [pricesAt,dif_pos empty,dif_neg hit]
        split
        · rename_i proof; simp [branch] at proof
        · rename_i other proof
          have equal : other=cut := Option.some.inj (proof.symm.trans branch)
          cases equal
          rfl
      rw [fees,←calls]
      simpa only [cost,selected,Nat.add_zero] using observed.2
    · rename_i branch
      have pay : ((pricesAt p x).map (amount (@fee))).sum=localBill x empty (@fee) := by
        simp only [pricesAt,localBill,dif_pos empty,dif_neg hit]
        split <;> split <;> simp_all
      exact ⟨same,cost.trans (congrArg _ pay.symm)⟩


end
end Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits
