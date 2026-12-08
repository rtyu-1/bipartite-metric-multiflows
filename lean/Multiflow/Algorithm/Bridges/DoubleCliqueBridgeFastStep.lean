import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
import Multiflow.Existence.Bridges.DoubleCliqueBridgeConstantPair
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeBilateralWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! Classify both shores by constant-pin bills. A pair of tight constants
gives the rich two-pole reduction immediately. When both shores are sparse,
use the two returned arm endpoints to test tight roots on demand. -/
namespace Multiflow.DoubleClique.Island.BridgeFastStep

open AlgorithmArithmeticSparse OptimizedPricing BridgeRouting BridgeSew BridgeRepair GateQuery EdgePriceQuery BridgePacketRead
open BridgeSparseProbe (Tight Read Probe Sparse)
variable {n m : ℕ} {G : Network n m}

private theorem monochrome {P : Tight n m}
    (mono : (∀ i : Fin n,¬P (.inl i)) ∨ (∀ j : Fin m,¬P (.inr j))) {r t : T n m} (pr : P r) (pt : P t) :
    r.isLeft=t.isLeft := by
  cases r with
  | inl a => cases t with
             | inl c => rfl
             | inr b => exact (mono.elim (fun h => h a pr) (fun h => h b pt)).elim
  | inr a => cases t with
             | inr c => rfl
             | inl b => exact (mono.elim (fun h => h b pt) (fun h => h a pr)).elim

private theorem sparse_of_miss {P : Tight n m}
    (mono : (∀ i : Fin n,¬P (.inl i)) ∨ (∀ j : Fin m,¬P (.inr j))) {fixed : List (T n m)}
    (cover : ∀ s t,P s → P t → dist s t=2 → s∈fixed ∧ t∈fixed)
    (miss : pair? fixed=none) : Sparse P := by
  intro a pa b pb
  by_contra neq
  have color := monochrome mono pa pb
  have far : dist a b=2 := by cases a <;> cases b <;> simp_all [dist]
  obtain ⟨fa,fb⟩ := cover a b pa pb far
  have entry : (a,b)∈fixed.flatMap (fun x => fixed.map (fun y => (x,y))) :=
    List.mem_flatMap.mpr ⟨a,fa,List.mem_map.mpr ⟨b,fb,rfl⟩⟩
  have fail := List.find?_eq_none.mp miss (a,b) entry
  exact fail (beq_iff_eq.mpr far)

/-- The one tagged edge carries both returned half-arms. Its copy-reader
uses the same physical row ledger for both tag positions. -/
def childRead {g : Bool} {e : Fin G.nE} {t : Terminal n m}
    (ps : GeneratorAssembly.Counts (child G (gateVertex e g) t)) :=
  let j : Fin (G.nE+1) := (0 : Fin 1).natAdd G.nE
  ps.length+CornerReadWork.measureCounts (RawPaths.positiveCounts ps) j j

def scalarPrice (G : Network n m) :=
  let s := 1+G.nV+G.nE
  1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4+1

def assemblyPrice (G : Network n m) :=
  128*(1+G.nV+G.nE)^2+16*G.nE*(n+m+1)+2*(G.nV*(n+m)+(n+m+1)*(12*G.nE+1))

private abbrev Calls (c : Fin G.nE→ℕ) (e : Fin G.nE) (side : Fin G.nV→Bool) :=
  ∀ (g : Bool) (t : Terminal n m),let w := gateVertex e g
    Work (Table (child G w t) (capacity c e side w t))

/-- Upper bounds on each shore price include its actual recursive solve and
path readback, or its terminal rich solve when the classifier finds a pair. -/
structure Receipt (pn : 0<n) (pm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (side : Fin G.nV→Bool) (recur : Calls c e side) (first : Bool) where
  work : Work (Table G c)
  paid : ∀ limit : Bool→ℕ,
    (∀ g t,(recur g t).ops+childRead (recur g t).value.val≤limit g) →
    (∀ g s t far rooted,(BridgeRichCompact.ofIntervals pn pm (bankCapacity c e side g) s t far rooted).ops≤limit g) →
    work.ops≤assemblyPrice G+6*scalarPrice G+3*limit first+limit (!first)

/-- All returned rows are on the parent's half-grid. The argument `first`
designates the smaller shore as measured before entering this schedule. -/
def measured (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV→Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : ∀ (g : Bool) (t : Terminal n m),let w := gateVertex e g
      Work (Table (child G w t) (capacity stock e side w t))) (first : Bool) : Receipt (by omega) (by omega) stock e side recur first := by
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
  let L := BridgeConstantPair.candidates G (cap false)
  let R := BridgeConstantPair.candidates G (cap true)
  let candidates (g : Bool) := if g then R.value else L.value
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
  let base (g : Bool) := BridgeConstantPair.centerBill G (cap g)
  let probe (g : Bool) (s : Nat) (eq : s=base g) (t : T n m) : Probe (P g t) :=
    let H := contract G (gateVertex e g) t
    let value := BoundedQuery.scalarReport (G:=H) pn pm (cap g)
    ⟨value.value == s,by
      rw [beq_iff_eq,eq,show base g = W G (cap g) from BridgeConstantPair.centerBill_eq _ (center g) _ (correct G)]
      exact GateQuery.tight_iff (cap g) _ t (gate g) (W G) (W H) (correct _) (correct _),value.ops+1⟩
  let call (g : Bool) : Read G (cap g) (gateVertex e g) (P g) := fun t free =>
    let ans := recur g t
    ⟨by
      rw [bank]
      exact BridgeShoreRead.readChild pn pm stock nd even single e (one e) ord side sep closed g t
        (by simpa only [P,bank] using free) ans.value,ans.ops+childRead ans.value.val⟩
  let rich (g : Bool) (s t : T n m) (hit : pair? (candidates g)=some (s,t)) : Work (Table G (cap g)) :=
    BridgeRichCompact.ofIntervals pn pm (cap g) s t (pair_spec hit).2.2 (by
      obtain ⟨ms,mt,far⟩ := pair_spec hit
      obtain ⟨f,fm,fs⟩ := tight g s ms
      obtain ⟨h,hh,ht⟩ := tight g t mt
      rw [bank] at fm hh ⊢
      exact rich_intervals stock nd even single one conn dual e _ _ (joins g) (gate (!g)) (gate g)
        side (across g) closed s t far f h fs ht fm hh)
  let finish (g : Bool) (ans : Work (BridgeCountSchedule.Outcome G (cap g) (cap (!g))
      (gateVertex e g) (gateVertex e (!g)))) : Work (Table G stock) :=
    ⟨BridgeCountSchedule.finish stock nd even single dual e (one e) ord side sep closed g (by simpa only [beq] using ans.value),
      128*(1+G.nV+G.nE)^2+16*G.nE*(n+m+1)+L.ops+R.ops+ans.ops⟩
  let oneRich (a b : Bool) (s t : T n m) (hit : pair? (candidates b)=some (s,t)) (sp : Sparse (P a)) :=
    let price := base a
    let sideOff (j : T n m) (col : j.isLeft = !s.isLeft) : ¬P b j := by
      intro h
      have same := monochrome (mono b) h (tight b s (pair_spec hit).1)
      cases s.isLeft <;> simp_all
    BridgeSparseProbe.versusRich hn hm (P a) (P b) sp (probe a price rfl) (!s.isLeft) sideOff
      (call a) (call b) (fun _ => rich b s t hit)
  have pinBound (g : Bool) (t : T n m) : (probe g (base g) rfl t).ops≤scalarPrice G := by
    have hc (j : Fin G.nE) : cap g j≤4*G.nE+1 := by
      rw [beq]; unfold bankCapacity; split <;> simp [one]
    exact Nat.add_le_add_right (BoundedQuery.scalarReport_physical (G:=contract G (gateVertex e g) t) pn pm (cap g) hc) 1
  have price (g : Bool) (res) : (finish g res).ops≤assemblyPrice G+res.ops := by
    have bound (b : Bool) : (BridgeConstantPair.candidates G (cap b)).ops≤G.nV*(n+m)+(n+m+1)*(12*G.nE+1) :=
      Nat.add_le_add_right (SparseNewton.Prepared.owner_table_ops G) _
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
  have one_bound (limit : Bool→ℕ)
      (child : ∀ g t,(recur g t).ops+childRead (recur g t).value.val≤limit g)
      (covered : ∀ g s t far rooted,(BridgeRichCompact.ofIntervals pn pm (bankCapacity stock e side g) s t far rooted).ops≤limit g)
      (a b : Bool) (s t : T n m) (hit sp) :
      (oneRich a b s t hit sp).ops≤scalarPrice G+limit a+limit b :=
    BridgeSparseProbe.versusRich_bound hn hm (P a) sp (probe a (base a) rfl) (limit a) (limit b) (scalarPrice G)
      (pinBound a) (P b) _ _ (call a) (call b) _ (fun t _ => child a t) (fun t _ => child b t)
      (rich_bound limit covered b s t hit)
  cases hs : pair? (candidates first) with
  | none =>
    cases hb : pair? (candidates (!first)) with
    | none =>
      let result := BridgeBilateral.run hn hm (sparse first hs) (sparse (!first) hb)
        (probe first (base first) rfl) (probe (!first) (base (!first)) rfl)
        (fun _ pa _ pb => monochrome (mono first) pa pb) (call first) (call (!first))
        (fun _ L z tight col => BridgeArmSupport.covers_color L z tight col)
      refine ⟨finish first result,?_⟩
      intro limit child covered
      have paid : result.ops ≤4*scalarPrice G+2*scalarPrice G+3*limit first+limit (!first) :=
        BridgeBilateral.run_ops hn hm _ _ _ _ _ _ _ _ _ _ _ _ (pinBound first) (pinBound (!first))
          (fun t _ => child first t) (fun t _ => child (!first) t)
      exact (price first result).trans (by omega)
    | some p =>
      let res := oneRich first (!first) p.1 p.2 hb (sparse _ hs)
      refine ⟨finish first res,?_⟩
      intro limit child covered
      have paid : res.ops≤scalarPrice G+limit first+limit (!first) := one_bound limit child covered first (!first) p.1 p.2 hb (sparse _ hs)
      exact (price first res).trans (by omega)
  | some p =>
    cases hb : pair? (candidates (!first)) with
    | none =>
      let res := oneRich (!first) first p.1 p.2 hs (sparse _ hb)
      let converted : Work (BridgeCountSchedule.Outcome G (cap (!first)) (cap (!(!first)))
          (gateVertex e (!first)) (gateVertex e (!(!first)))) := ⟨by simpa only [Bool.not_not] using res.value,res.ops⟩
      let out := finish (!first) converted
      refine ⟨out,?_⟩
      intro limit child covered
      have paid : res.ops≤scalarPrice G+limit (!first)+limit first := one_bound limit child covered (!first) first p.1 p.2 hs (sparse _ hb)
      have restore : out.ops≤assemblyPrice G+res.ops := price (!first) converted
      exact restore.trans (by omega)
    | some q =>
      let a := rich first p.1 p.2 hs
      let b := rich (!first) q.1 q.2 hb
      let res : Work (BridgeCountSchedule.Outcome G (cap first) (cap (!first)) (gateVertex e first) (gateVertex e (!first))) := ⟨.close a.value b.value,a.ops+b.ops⟩
      refine ⟨finish first res,?_⟩
      intro limit child covered
      have x : a.ops≤limit first := rich_bound limit covered first p.1 p.2 hs
      have y : b.ops≤limit (!first) := rich_bound limit covered (!first) q.1 q.2 hb
      have paid : res.ops≤limit first+limit (!first) := Nat.add_le_add x y
      exact (price first res).trans (by omega)

/-- Public runtime projection of the measured single bridge. -/
def run (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock)
    (even : InnerEuler G stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV→Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : Calls stock e side) (first : Bool) : Work (Table G stock) :=
  (measured hn hm stock nd even single one conn e ord side sep closed recur first).work

/-- A rich terminal solve consumes its own shore budget. The remaining
arithmetic at the parent consists of the six scalar probes and assembly. -/
theorem run_work (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV→Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : Calls stock e side) (first : Bool) (limit : Bool→ℕ)
    (child : ∀ g t,(recur g t).ops+childRead (recur g t).value.val≤limit g)
    (rich : ∀g,BridgeRichCompact.budget G (∑j,bankCapacity stock e side g j)≤limit g) :
    (run hn hm stock nd (fun v h => by rw [normal.2 v h];decide) single one conn e ord side sep closed recur first).ops≤
      assemblyPrice G+6*scalarPrice G+3*limit first+limit (!first) := by
  apply (measured hn hm stock nd _ single one conn e ord side sep closed recur first).paid limit child
  intro g s t apart rooted
  apply (BridgeRichCompact.ofIntervals_work _ _ _ _ _ apart rooted _).trans (rich g)
  intro v ordinary
  rw [←normal.2 v ordinary]
  have le (j) : bankCapacity stock e side g j≤stock j := by unfold bankCapacity;split <;> omega
  apply Finset.sum_le_sum
  intro j _
  dsimp only
  split <;> split <;> first | exact Nat.add_le_add (le _) (le _) | exact Nat.add_le_add (le _) le_rfl |
    exact Nat.add_le_add le_rfl (le _) | exact le_rfl

end Multiflow.DoubleClique.Island.BridgeFastStep
