import Multiflow.Complexity.Recursion.DoubleCliqueBridgeCallbackVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedRoot
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeWarmStep

/-! Each test at a physical bridge compares the contracted optimum with a
bank's measured center bill. Compute that optimum with rounded pricing,
then use the ordinary sparse or rich scheduling and path assembly. -/
namespace Multiflow.DoubleClique.Island.RoundedBridge
open AlgorithmArithmeticSparse OptimizedPricing BridgeRouting BridgeSew BridgeRepair GateQuery EdgePriceQuery BridgePacketRead
open BridgeSparseProbe (Tight Read Probe Sparse)
open BridgeFastStep (childRead assemblyPrice)
open private monochrome sparse_of_miss from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFastStep
open BridgeBatchSearch (Cut)
open BridgeWarmStep (Child Small Large Permit Free)
variable {n m : ℕ} {G : Network n m}

/-- A gate comparison prices a contraction of the selected bank. The
cached capacities are the ones evaluated by the solver. Their equality
with the physical bank is carried as an erased argument. -/
def gatePrice (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G)
    (g : Bool) (t : T n m) (cached : Fin G.nE→ℕ)
    (_same : cached=bankCapacity stock cut.edge cut.side g) :=
  RoundedScalar.report (G:=contract G (gateVertex cut.edge g) t) pn pm cached

/-- The rich solve uses the two roots selected from this physical bank. The
capacity table may be cached; the pair identity is proof data so the
production call retains the same computational inputs. -/
def selectedRich (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G)
    (g : Bool) (cached : Fin G.nE→ℕ) (_same : cached=bankCapacity stock cut.edge cut.side g)
    (s t : Terminal n m)
    (_chosen : BridgeBankLedger.firstPair (BridgeBankLedger.measure G
      (bankCapacity stock cut.edge cut.side g)).value.2=some (s,t))
    (apart : dist s t=2) (rooted : ∀ F : Stock G, Feasible G cached F → ∀ z∈F, 0<z.2 →
      (dist s z.1.src + dist t z.1.src = 2) ∧ (dist s z.1.dst + dist t z.1.dst = 2))
    (fee : RoundedMidpointLeaf.AnySquareFee := fun {_} _ _ => 0) : Work (Table G cached) :=
  RoundedRichBridge.ofIntervals pn pm cached s t apart rooted (@fee)

/-- The observed ledger assigns the gate queries their rounded scalar charge.
The existence of child tables is used only to justify the sparse/sparse bound. -/
def Paid (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first) (ops : ℕ) : Prop :=
  (∀ g t, Nonempty (Child stock cut g t)) → ∀ fee : ℕ,
    (∀ g t, (gatePrice pn pm stock cut g t (bankCapacity stock cut.edge cut.side g) rfl).ops+1≤fee) →
    ∀ limit : Bool → ℕ,
    (∀ t f price eq,(small t f price eq).ops+childRead (small t f price eq).value.val≤limit first) →
    (∀ t f p price eq,(large t f p price eq).ops+childRead (large t f p price eq).value.val≤limit (!first)) →
    (∀ g s t far rooted,(RoundedRichBridge.ofIntervals pn pm (bankCapacity stock cut.edge cut.side g)
      s t far rooted).ops≤limit g) →
    ops≤assemblyPrice G+6*fee+3*limit first+limit (!first)

set_option maxHeartbeats 1000000 in
private def measuredPaid (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first)
    :
    {r : BridgeCallbackVisits.Receipt n m (Table G stock) // BridgePacketUnits.Units r.actual.value.val ∧
      Paid (by omega) (by omega) stock cut first small large r.actual.ops} := by
  let e := cut.edge
  let side := cut.side
  have ord := cut.ordinary
  have sep : side (G.edge e).1≠side (G.edge e).2 := cut.separates
  have closed := cut.closed
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let dual := pinned_minmax G pn pm
  let A := Vector.ofFn (bankCapacity stock e side false)
  let B := Vector.ofFn (bankCapacity stock e side true)
  let cap (g : Bool) (j : Fin G.nE) := (if g then B else A)[j.val]
  have beq (g : Bool) : cap g=bankCapacity stock e side g := by
    funext j
    cases g <;> simp [cap,A,B]
  have bank (g : Bool) : cap g=shoreCapacity G stock e side (side (gateVertex e g)) :=
    (beq g).trans (bankCapacity_eq stock e side g)
  let P (g : Bool) (t : T n m) := ∃ f∈minimizers G (cap g),f.val (gateVertex e g)=natural t
  have center (g : Bool) : SaturatedCenter.pin G ∈ minimizers G (cap g) :=
    bank g ▸ shore_center stock nd even single e (one e) ord side sep closed _
  have gate (g : Bool) : CutParity.Ordinary G (gateVertex e g) := by
    cases g <;> simp only [gateVertex,Bool.false_eq_true,if_false,if_true] <;> first | exact ord.1 | exact ord.2
  have joins (g : Bool) : G.Joins e (gateVertex e (!g)) (gateVertex e g) := by
    cases g <;> simp [gateVertex,Network.Joins]
  have across (g : Bool) : side (gateVertex e (!g))≠side (gateVertex e g) := by
    cases g <;> simp [gateVertex,sep,sep.symm]
  let W (H : Network n m) := BoundedQuery.value (G:=H) pn pm
  have correct (H : Network n m) : ExactValue H (W H) := BoundedQuery.exact_value pn pm
  have mono (g : Bool) : (∀ i : Fin n,¬P g (.inl i)) ∨ (∀ j : Fin m,¬P g (.inr j)) := by
    by_cases h : ∀ a : Fin n,¬P g (.inl a)
    · exact Or.inl h
    push_neg at h
    obtain ⟨a,ha⟩ := h
    refine Or.inr (fun b hb => ?_)
    have witness (t : T n m) (ht : P g t) :
        ∃ f : Pinned G,f.val (gateVertex e g)=natural t ∧ pinnedCost (erase stock e) f=terminalCeiling G stock := by
      apply (mem_physical_shore_roots stock nd e _ side closed even single (one e) ord sep (gate g) W correct t).mp
      rw [GateQuery.mem_tightRoots _ _ (gate g) W correct]
      simpa only [P,bank] using ht
    obtain ⟨f,fw,fv⟩ := witness _ ha
    obtain ⟨h,hw,hv⟩ := witness _ hb
    exact physical_roots_monochrome stock nd e _ side closed _ (joins g) (gate (!g)) (gate g) (across g)
      even single (one e) a b f h fw hw fv hv
  let L := BridgeBankLedger.measure G (cap false)
  let R := BridgeBankLedger.measure G (cap true)
  let candidates (g : Bool) := if g then R.value.2 else L.value.2
  have identify (g : Bool) : candidates g=(BridgeConstantPair.candidates G (cap g)).value := by cases g <;> rfl
  have sparse (g : Bool) (h : pair? (candidates g)=none) : Sparse (P g) := by
    apply sparse_of_miss (mono g) _ h
    intro s t fs gt far
    rw [identify,bank]
    exact BridgeConstantPair.covered stock nd even single one conn dual e _ _ (joins g) (gate (!g)) (gate g)
      side (across g) closed s t far (by simpa only [P,bank] using fs) (by simpa only [P,bank] using gt)
  have tight (g : Bool) (t : T n m) (mem : t∈candidates g) : P g t := by
    rw [identify] at mem
    exact BridgeConstantPair.sound _ (center g) _ (gate g) _ mem
  let base (g : Bool) := if g then R.value.1 else L.value.1
  have base_eq (g : Bool) : base g=BridgeConstantPair.centerBill G (cap g) := by cases g <;> rfl
  have shifted (g : Bool) : base g+2=BridgeConstantPair.centerBill G (bankCapacity stock cut.edge cut.side g)+2 := by
    rw [base_eq,beq]
  let probe (g : Bool) (s : Nat) (eq : s=base g) (t : T n m) : Probe (P g t) :=
    let H := contract G (gateVertex e g) t
    let value := gatePrice pn pm stock cut g t (cap g) (beq g)
    ⟨value.value.2 == s,by
      rw [beq_iff_eq, show value.value.2 = W H (cap g) from RoundedScalar.scalar_value (G:=H) pn pm (cap g),eq,show base g = W G (cap g) from (base_eq g).trans (BridgeConstantPair.centerBill_eq _ (center g) _ (correct G))]
      exact GateQuery.tight_iff (cap g) _ t (gate g) (W G) (W H) (correct _) (correct _),value.ops+1⟩
  let read (g : Bool) (t : T n m) (free : ¬P g t) (ans : Work (Child stock cut g t)) :
      Work (ShoreData G (cap g) (gateVertex e g) t) :=
    ⟨by
      rw [bank]
      exact BridgeShoreRead.readChild pn pm stock nd even single e (one e) ord side sep closed g t
        (by simpa only [P,bank] using free) ans.value,ans.ops+childRead ans.value.val⟩
  let lc : Read G (cap first) (gateVertex e first) (P first) := fun t free => read first t free (small t (by simpa only [Free,P,beq] using free) (base first+2) (shifted first))
  let rc : BridgeRichPermit.Allowed stock (cap first) (cap (!first)) e first (P (!first)) := fun t free permit =>
    read (!first) t free (large t (by simpa only [Free,P,beq] using free)
      (by unfold Permit; rw [←beq first,←beq (!first)]; exact @permit) (base (!first)+2) (shifted (!first)))
  have head_eq (g : Bool) : BridgeBankLedger.firstPair (candidates g)=pair? (candidates g) := by
    apply BridgeBankLedger.firstPair_eq
    · cases g <;> apply BridgeBankLedger.distinct
    · intro s hs t ht
      exact monochrome (mono g) (tight g s hs) (tight g t ht)
  have measuredPair (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) :
      BridgeBankLedger.firstPair (BridgeBankLedger.measure G (bankCapacity stock e side g)).value.2=some (s,t) := by
    rw [←beq g]
    have actual : (BridgeBankLedger.measure G (cap g)).value.2=candidates g := by cases g <;> rfl
    rw [actual,head_eq,hit]
  let rich (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) : Work (Table G (cap g)) :=
    selectedRich pn pm stock cut g (cap g) (beq g) s t (measuredPair g s t hit) (pair_spec hit).2.2 (by
      obtain ⟨ms,mt,far⟩ := pair_spec hit
      obtain ⟨f,fm,fs⟩ := tight g s ms
      obtain ⟨h,hh,ht⟩ := tight g t mt
      rw [bank] at fm hh ⊢
      exact rich_intervals stock nd even single one conn dual e _ _ (joins g) (gate (!g)) (gate g)
        side (across g) closed s t far f h fs ht fm hh)
  let packet (g : Bool) (ans : Work (BridgeCountSchedule.Outcome G (cap g) (cap (!g))
      (gateVertex e g) (gateVertex e (!g)))) :=
    BridgePacketUnits.finish stock nd even single dual e (one e) ord side sep closed g (cap g) (cap (!g))
      (bank g) (bank (!g)) ans.value
  let finish (g : Bool) (ans : Work (BridgeCountSchedule.Outcome G (cap g) (cap (!g))
      (gateVertex e g) (gateVertex e (!g)))) : Work (Table G stock) :=
    ⟨(packet g ans).val,128*(1+G.nV+G.nE)^2+16*G.nE*(n+m+1)+L.ops+R.ops+ans.ops⟩
  let finishLog (g : Bool)
      (r : BridgeCallbackVisits.Receipt n m (BridgeCountSchedule.Outcome G (cap g) (cap (!g))
        (gateVertex e g) (gateVertex e (!g)))) :=
    r.restore (fun rows => (packet g ⟨rows,0⟩).val)
      (128*(1+G.nV+G.nE)^2+16*G.nE*(n+m+1)+L.ops+R.ops)
  have units (g : Bool) (res) : BridgePacketUnits.Good res.value → BridgePacketUnits.Units (finish g res).value.val :=
    (packet g res).property
  have richUnits (g : Bool) (s t : T n m) (hit) : BridgePacketUnits.Units (rich g s t hit).value.val :=
    RoundedRichBridge.rich_units pn pm (cap g) s t _ _
  have off (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) :
      ∀ j : T n m,j.isLeft = !s.isLeft → ¬P g j := by
    intro j col h
    have same := monochrome (mono g) h (tight g s (pair_spec hit).1)
    cases s.isLeft <;> simp_all
  have pinBound (fee : ℕ)
      (fees : ∀ h t, (gatePrice pn pm stock cut h t (bankCapacity stock e side h) rfl).ops+1≤fee)
      (g : Bool) (t : T n m) : (probe g (base g) rfl t).ops≤fee := by
    change (RoundedScalar.report (G:=contract G (gateVertex e g) t) pn pm (cap g)).ops+1≤fee
    rw [beq]
    exact fees g t
  have price (g : Bool) (res) : (finish g res).ops≤assemblyPrice G+res.ops := by
    have left := BridgeBankLedger.measure_ops (cap false)
    have right := BridgeBankLedger.measure_ops (cap true)
    dsimp only [finish,assemblyPrice]
    change _+L.ops+R.ops+res.ops≤_
    change L.ops≤_ at left
    change R.ops≤_ at right
    omega
  have rich_bound (limit : Bool→ℕ)
      (covered : ∀ g s t far rooted,(RoundedRichBridge.ofIntervals pn pm (bankCapacity stock e side g)
        s t far rooted).ops≤limit g) (g : Bool) (s t : T n m) (hit) : (rich g s t hit).ops≤limit g := by
    unfold rich selectedRich
    have h := covered g s t
    rw [←beq g] at h
    apply h
  cases firstHit : BridgeBankLedger.firstPair (candidates first) with
  | none =>
    have hs := (head_eq first).symm.trans firstHit
    cases secondHit : BridgeBankLedger.firstPair (candidates (!first)) with
    | none =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let covers := fun s (L : ShoreData G (cap first) (gateVertex e first) s) z tight col =>
        BridgeArmSupport.covers_color L z tight col
      let right := fun z : BridgeLargeTag.Plan G (cap first) (gateVertex e first) (P first) (P (!first)) =>
        rc z.tag z.free (BridgeRichPermit.plan_permit stock _ _ cut first lc z)
      let result := BridgeCallbackVisits.sparseReceipt hn hm (sparse first hs) (sparse (!first) hb)
        (probe first (base first) rfl) (probe (!first) (base (!first)) rfl)
        (fun _ pa _ pb => monochrome (mono first) pa pb) lc covers right
      refine ⟨finishLog first result,units first result.actual (BridgePacketUnits.complete_units _ _ _),?_⟩
      intro grid fee fees limit lo hi _
      have available (t : Terminal n m) (h : ¬P (!first) t) : Nonempty (ShoreData G (cap (!first)) (gateVertex e (!first)) t) := by
        obtain ⟨A⟩ := grid (!first) t
        exact ⟨(read (!first) t h ⟨A,0⟩).value⟩
      have paid : result.actual.ops≤4*fee+2*fee+3*limit first+limit (!first) :=
        BridgeSelectedCall.run_ops hn hm _ _ _ _ _ _ _ _ available _ _ _ _ (pinBound fee fees _) (pinBound fee fees _)
          (fun t _ => lo t _ _ _) (hi _ _ _ _ _)
      exact (price first result.actual).trans (by omega)
    | some p =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a (_ : Unit) := rich (!first) p.1 p.2 hb
      let res := BridgeCallbackVisits.largeRichReceipt hn hm e first ord (sparse first hs) (probe first (base first) rfl)
        (!p.1.isLeft) (off _ _ _ hb) lc rc a
      refine ⟨finishLog first res,units first res.actual (BridgePacketUnits.largeRich_units hn hm e first ord
        (sparse first hs) (probe first (base first) rfl) (!p.1.isLeft) (off _ _ _ hb) lc rc a (richUnits _ _ _ hb)),?_⟩
      intro _ fee fees limit lo hi covered
      have paid : res.actual.ops≤fee+limit first+limit (!first) :=
        BridgeRichPermit.largeRich_ops hn hm e first ord (sparse first hs) (probe first (base first) rfl)
          (!p.1.isLeft) (off _ _ _ hb) lc rc a _ _ _ (pinBound fee fees first)
          (fun t _ => lo t _ _ _) (fun t _ _ => hi t _ _ _ _) (rich_bound limit covered _ _ _ hb)
      exact (price first res.actual).trans (by omega)
  | some p =>
    have hs := (head_eq first).symm.trans firstHit
    cases secondHit : BridgeBankLedger.firstPair (candidates (!first)) with
    | none =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a (_ : Unit) := rich first p.1 p.2 hs
      have full : Nonempty (BridgePacketTransfer.Full G (cap first)) := by
        rw [beq]
        exact ⟨BridgeRichPermit.fullBank pn pm stock even nd single one cut first (beq first ▸ (a ()).value)⟩
      let res := BridgeCallbackVisits.largeSparseReceipt hn hm e first ord (sparse (!first) hb) (probe (!first) (base (!first)) rfl)
        (!p.1.isLeft) (off _ _ _ hs) lc rc a full
      let align := BridgePacketUnits.changeEnd (l:=!first) cap (gateVertex (G:=G) e) (Bool.not_not first).symm
      let converted := res.mapValue (fun rows => (align rows).val)
      refine ⟨finishLog (!first) converted,units (!first) converted.actual ((align res.actual.value).property
        (BridgePacketUnits.largeSparse_units hn hm e first ord (sparse (!first) hb) (probe (!first) (base (!first)) rfl)
          (!p.1.isLeft) (off _ _ _ hs) lc rc a full (richUnits _ _ _ hs))),?_⟩
      intro _ fee fees limit lo hi covered
      have paid : res.actual.ops≤fee+limit (!first)+limit first :=
        BridgeRichPermit.largeSparse_ops hn hm e first ord (sparse (!first) hb) (probe (!first) (base (!first)) rfl)
          (!p.1.isLeft) (off _ _ _ hs) lc rc a full _ _ _ (pinBound fee fees (!first))
          (fun t _ => lo t _ _ _) (fun t _ _ => hi t _ _ _ _) (rich_bound limit covered _ _ _ hs)
      have restore : (finish (!first) converted.actual).ops≤assemblyPrice G+res.actual.ops :=
        price (!first) converted.actual
      exact restore.trans (by omega)
    | some q =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a := rich first p.1 p.2 hs
      let b := rich (!first) q.1 q.2 hb
      let res : BridgeCallbackVisits.Receipt n m (BridgeCountSchedule.Outcome G (cap first) (cap (!first))
          (gateVertex e first) (gateVertex e (!first))) := BridgeCallbackVisits.richReceipt a b
      refine ⟨finishLog first res,units first res.actual ⟨richUnits _ _ _ hs,richUnits _ _ _ hb⟩,?_⟩
      intro _ fee _ limit _ _ covered
      have paid : res.actual.ops≤limit first+limit (!first) :=
        Nat.add_le_add (rich_bound limit covered _ _ _ hs) (rich_bound limit covered _ _ _ hb)
      exact (price first res.actual).trans (by omega)

def measuredWithCalls (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first)
    :
    {r : BridgeCallbackVisits.Receipt n m (Table G stock) // BridgePacketUnits.Units r.actual.value.val} :=
  let r := measuredPaid hn hm stock nd even single one conn cut first small large
  ⟨r.val,r.property.1⟩

theorem measured_paid (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first) :
    Paid (by omega) (by omega) stock cut first small large
      (measuredWithCalls hn hm stock nd even single one conn cut first small large).val.actual.ops :=
  (measuredPaid hn hm stock nd even single one conn cut first small large).property.2

/-- The solver projects the ordinary result; constructing or replaying
the delayed list of diagnostic calls is unnecessary for this entry. -/
def measured (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first) :
    {r : Work (Table G stock) // BridgePacketUnits.Units r.value.val} :=
  let r := measuredWithCalls hn hm stock nd even single one conn cut first small large
  ⟨r.val.actual,r.property⟩

/-- The full physical scheduler, including the bank tables, tag selection
and path restoration, has exactly the callback multiplicities recorded here. -/
theorem measured_calls (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first) (fee : BridgeCallbackVisits.Call n m → ℕ) :
    let visits := (measuredWithCalls hn hm stock nd even single one conn cut first small large).val
    let original := (measured hn hm stock nd even single one conn cut first small large).val
    (visits.observed fee).value=original.value ∧
      (visits.observed fee).ops=original.ops+(visits.calls.map fee).sum :=
  (measuredWithCalls hn hm stock nd even single one conn cut first small large).val.agrees fee

end Multiflow.DoubleClique.Island.RoundedBridge
