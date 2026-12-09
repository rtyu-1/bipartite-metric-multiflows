import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketUnits
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSelectedCall
import Multiflow.Existence.Bridges.DoubleCliqueBridgePermittedCut
import Multiflow.Existence.Bridges.DoubleCliqueBridgeFirstPair
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFastStep

/-! Execute one classified physical cut, giving every larger tagged call its
actual transfer permit. Small tagged calls and independent rich solves use
separate continuations. The returned ledger belongs to these very calls. -/
namespace Multiflow.DoubleClique.Island.BridgeWarmStep
open AlgorithmArithmeticSparse OptimizedPricing BridgeRouting BridgeSew BridgeRepair GateQuery EdgePriceQuery BridgePacketRead
open BridgeSparseProbe (Tight Read Probe Sparse)
open BridgeFastStep (childRead scalarPrice assemblyPrice)
open private monochrome sparse_of_miss from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFastStep
open BridgeBatchSearch (Cut)
variable {n m : ℕ} {G : Network n m}

abbrev Child (stock : Fin G.nE→ℕ) (cut : Cut G) (side : Bool) (t : Terminal n m) :=
  let w := gateVertex (G:=G) cut.edge side
  Table (child G w t) (capacity stock cut.edge cut.side w t)

abbrev Free (stock : Fin G.nE→ℕ) (cut : Cut G) (g : Bool) (t : Terminal n m) :=
  ¬∃ f∈minimizers G (bankCapacity stock cut.edge cut.side g),f.val (gateVertex cut.edge g)=natural t

abbrev Small (stock : Fin G.nE→ℕ) (cut : Cut G) (g : Bool) :=
  ∀ t : Terminal n m,Free stock cut g t →
    (price : ℕ) → price=BridgeConstantPair.centerBill G (bankCapacity stock cut.edge cut.side g)+2 →
    Work (Child stock cut g t)

abbrev Permit (stock : Fin G.nE→ℕ) (cut : Cut G) (g : Bool) (t : Terminal n m) :=
  BridgeRichPermit.Permit stock (bankCapacity stock cut.edge cut.side g)
    (bankCapacity stock cut.edge cut.side (!g)) cut.edge g t

abbrev Large (stock : Fin G.nE→ℕ) (cut : Cut G) (g : Bool) :=
  ∀ t : Terminal n m,Free stock cut (!g) t → Permit stock cut g t →
      (price : ℕ) → price=BridgeConstantPair.centerBill G (bankCapacity stock cut.edge cut.side (!g))+2 →
      Work (Child stock cut (!g) t)

structure Receipt (pn : 0<n) (pm : 0<m) (stock : Fin G.nE→ℕ) (cut : Cut G) (g : Bool)
    (small : Small stock cut g) (large : Large stock cut g) where
  work : Work (Table G stock)
  units : BridgePacketUnits.Units work.value.val
  paid : ∀ limit : Bool→ℕ,
    (∀ t f price eq,(small t f price eq).ops+childRead (small t f price eq).value.val≤limit g) →
    (∀ t f p price eq,(large t f p price eq).ops+childRead (large t f p price eq).value.val≤limit (!g)) →
    (∀ h s t far rooted,(BridgeRichCompact.ofIntervals pn pm (bankCapacity stock cut.edge cut.side h) s t far rooted).ops≤limit h) →
    work.ops≤assemblyPrice G+6*scalarPrice G+3*limit g+limit (!g)

def measured (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock={SaturatedCenter.pin G}) (one : ∀j,stock j=1)
    (conn : NoSleeves.Connected stock) (cut : Cut G) (first : Bool)
    (small : Small stock cut first) (large : Large stock cut first)
    (gridTable : ∀ g t, Nonempty (Child stock cut g t)) :
    Receipt (by omega) (by omega) stock cut first small large := by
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
    let value := BoundedQuery.scalarReport (G:=H) pn pm (cap g)
    ⟨value.value == s,by
      rw [beq_iff_eq,eq,show base g = W G (cap g) from (base_eq g).trans (BridgeConstantPair.centerBill_eq _ (center g) _ (correct G))]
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
  let rich (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) : Work (Table G (cap g)) :=
    BridgeRichCompact.ofIntervals pn pm (cap g) s t (pair_spec hit).2.2 (by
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
  have units (g : Bool) (res) : BridgePacketUnits.Good res.value → BridgePacketUnits.Units (finish g res).value.val :=
    (packet g res).property
  have richUnits (g : Bool) (s t : T n m) (hit) : BridgePacketUnits.Units (rich g s t hit).value.val :=
    BridgePacketUnits.rich_units pn pm (cap g) s t _ _
  have off (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) :
      ∀ j : T n m,j.isLeft = !s.isLeft → ¬P g j := by
    intro j col h
    have same := monochrome (mono g) h (tight g s (pair_spec hit).1)
    cases s.isLeft <;> simp_all
  have pinBound (g : Bool) (t : T n m) : (probe g (base g) rfl t).ops≤scalarPrice G := by
    have hc (j : Fin G.nE) : cap g j≤4*G.nE+1 := by
      rw [beq]; unfold bankCapacity; split <;> simp [one]
    exact Nat.add_le_add_right (BoundedQuery.scalarReport_physical (G:=contract G (gateVertex e g) t) pn pm (cap g) hc) 1
  have price (g : Bool) (res) : (finish g res).ops≤assemblyPrice G+res.ops := by
    have bound (b : Bool) := BridgeBankLedger.measure_ops (cap b)
    have left := bound false
    have right := bound true
    dsimp only [finish,assemblyPrice]
    change _+L.ops+R.ops+res.ops≤_
    change L.ops≤_ at left
    change R.ops≤_ at right
    omega
  have rich_bound (limit : Bool→ℕ)
      (covered : ∀ g s t far rooted,(BridgeRichCompact.ofIntervals pn pm (bankCapacity stock e side g) s t far rooted).ops≤limit g)
      (g : Bool) (s t : T n m) (hit) : (rich g s t hit).ops≤limit g := by
    unfold rich
    have h := covered g s t
    rw [←beq g] at h
    apply h
  have head_eq (g : Bool) : BridgeBankLedger.firstPair (candidates g)=pair? (candidates g) := by
    apply BridgeBankLedger.firstPair_eq
    · cases g <;> apply BridgeBankLedger.distinct
    · intro s hs t ht
      exact monochrome (mono g) (tight g s hs) (tight g t ht)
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
      let result := BridgeSelectedCall.run hn hm (sparse first hs) (sparse (!first) hb)
        (probe first (base first) rfl) (probe (!first) (base (!first)) rfl)
        (fun _ pa _ pb => monochrome (mono first) pa pb) lc covers right
      refine ⟨finish first result,units first result (BridgePacketUnits.complete_units _ _ _),?_⟩
      intro limit lo hi covered
      have available (t : Terminal n m) (h : ¬P (!first) t) : Nonempty (ShoreData G (cap (!first)) (gateVertex e (!first)) t) := by
        obtain ⟨A⟩ := gridTable (!first) t
        exact ⟨(read (!first) t h ⟨A,0⟩).value⟩
      have paid : result.ops≤4*scalarPrice G+2*scalarPrice G+3*limit first+limit (!first) :=
        BridgeSelectedCall.run_ops hn hm _ _ _ _ _ _ _ _ available _ _ _ _ (pinBound _) (pinBound _)
          (fun t _ => lo t _ _ _) (hi _ _ _ _ _)
      exact (price first result).trans (by omega)
    | some p =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a := rich (!first) p.1 p.2 hb
      let res := BridgeRichPermit.largeRich hn hm e first ord (sparse first hs) (probe first (base first) rfl)
        (!p.1.isLeft) (off _ _ _ hb) lc rc (fun _ => a)
      refine ⟨finish first res,units first res (BridgePacketUnits.largeRich_units hn hm e first ord _ _ _ _ _ _ _ (richUnits _ _ _ hb)),?_⟩
      intro limit lo hi covered
      have paid : res.ops≤scalarPrice G+limit first+limit (!first) :=
        BridgeRichPermit.largeRich_ops hn hm _ _ _ _ _ _ _ _ _ _ _ _ _ (pinBound _)
          (fun t _ => lo t _ _ _) (fun t _ _ => hi t _ _ _ _) (rich_bound limit covered _ _ _ hb)
      exact (price first res).trans (by omega)
  | some p =>
    have hs := (head_eq first).symm.trans firstHit
    cases secondHit : BridgeBankLedger.firstPair (candidates (!first)) with
    | none =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a := rich first p.1 p.2 hs
      have full : Nonempty (BridgePacketTransfer.Full G (cap first)) := by
        rw [beq]
        exact ⟨BridgeRichPermit.fullBank pn pm stock even nd single one cut first (beq first ▸ a.value)⟩
      let res := BridgeRichPermit.largeSparse hn hm e first ord (sparse (!first) hb) (probe (!first) (base (!first)) rfl)
        (!p.1.isLeft) (off _ _ _ hs) lc rc (fun _ => a) full
      let aligned := BridgePacketUnits.changeEnd cap (gateVertex (G:=G) e) (Bool.not_not first).symm res.value
      let converted : Work (BridgeCountSchedule.Outcome G (cap (!first)) (cap (!(!first)))
          (gateVertex e (!first)) (gateVertex e (!(!first)))) := ⟨aligned.val,res.ops⟩
      refine ⟨finish (!first) converted,units (!first) converted (aligned.property
        (BridgePacketUnits.largeSparse_units hn hm e first ord _ _ _ _ _ _ _ full (richUnits _ _ _ hs))),?_⟩
      intro limit lo hi covered
      have paid : res.ops≤scalarPrice G+limit (!first)+limit first :=
        BridgeRichPermit.largeSparse_ops hn hm _ _ _ _ _ _ _ _ _ _ full _ _ _ (pinBound _)
          (fun t _ => lo t _ _ _) (fun t _ _ => hi t _ _ _ _) (rich_bound limit covered _ _ _ hs)
      have restore : (finish (!first) converted).ops≤assemblyPrice G+res.ops := price (!first) converted
      exact restore.trans (by omega)
    | some q =>
      have hb := (head_eq (!first)).symm.trans secondHit
      let a := rich first p.1 p.2 hs
      let b := rich (!first) q.1 q.2 hb
      let res : Work (BridgeCountSchedule.Outcome G (cap first) (cap (!first)) (gateVertex e first) (gateVertex e (!first))) :=
        ⟨.close a.value b.value,a.ops+b.ops⟩
      refine ⟨finish first res,units first res ⟨richUnits _ _ _ hs,richUnits _ _ _ hb⟩,?_⟩
      intro limit _ _ covered
      have paid : res.ops≤limit first+limit (!first) :=
        Nat.add_le_add (rich_bound limit covered _ _ _ hs) (rich_bound limit covered _ _ _ hb)
      exact (price first res).trans (by omega)

end Multiflow.DoubleClique.Island.BridgeWarmStep
