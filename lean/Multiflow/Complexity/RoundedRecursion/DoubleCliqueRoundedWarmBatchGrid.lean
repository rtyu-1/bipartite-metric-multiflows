import Mathlib.Data.Erased
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmInputs
import Multiflow.Complexity.Recursion.DoubleCliqueWarmBatchGrid

/-! A warm phase on the physical worklist. All fork probes and all
positive-edge and corner batches use rounded pricing. The archive and
pending worklist belong to the callback actually reached by these probes. -/
namespace Multiflow.DoubleClique.Island.RoundedWarmBatchGrid
open GeneratorAssembly FrozenEdgeArchive FrozenBatchSelector FrozenBatchPhase ForkGridPhase
open PersistentForkLoop ForkValueScan ForkPhaseWork ForkTagPhases OptimizedPricing EdgePriceQuery
open WarmBatchGrid (FourBound LeafWithinScore LeafWithinRank)
open private F attained found child_unit base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scanWork scanWork_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private report output tag_unit tag_euler tag_base tagRead from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
open private fitSize forkReadBill tagReadBill from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private size_fits from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases
open private Multiflow.DoubleClique.Island.RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m k : ℕ}

def forkPrice (hn : 0<n) (hm : 0<m) : Backend n m :=
  fun G c =>
    let out := RoundedScalar.report (G:=G) hn hm c
    ⟨out.value.2,out.ops⟩

private theorem values_eq (hn : 0<n) (hm : 0<m) :
    values (forkPrice hn hm) = values (F hn hm) :=
  funext fun _G => funext fun c => RoundedScalar.scalar_value hn hm c

theorem fork_scan (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE→ℕ}
    (base : ℕ) (vs : List (Fin G.nV)) (u : ∀e,c e≤1) {S : ℕ} (room : ForkTagPotential.size G c≤S) :
    let q := scanWork (forkPrice hn hm) base G c vs
    q.value=(scanWork (F hn hm) base G c vs).value ∧
      q.ops≤q.value.calls*RoundedPositiveCalls.allowance n m S ∧
      q.value.calls+3*q.value.pending.length≤3*vs.length := by
  have init : Within G.nV (G.nE+∑ e,c e) G c := ⟨le_rfl,le_rfl,u⟩
  have cert := scanWork_spec (forkPrice hn hm) base vs init (B:=RoundedPositiveCalls.allowance n m S) (by
    intro H d h
    have hdim := (size_fits (c:=c) h).trans room
    have le := RoundedPositiveCalls.labels_cost (G:=H) hn hm d (fun i => (h.unit i).trans (by omega))
    exact le.trans (Multiflow.DoubleClique.Island.RoundedPositiveCalls.allowance_mono hdim))
  refine ⟨cert.1.trans ?_,cert.2,?_⟩
  · rw [values_eq,scan_eq hn hm base G c vs u]
  · rw [cert.1]
    exact scan_count _ base vs

theorem read_dead (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀ j,o.capacity j≤1) (eu : InnerEuler o.graph o.capacity)
    (a : Archive o.graph o.capacity) (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    (RoundedPositiveCalls.read hn hm o unit eu a S room).next.dead=a.dead := by
  let owners := OptimizedPricing.SparseNewton.Prepared.ownerTable o.graph
  let U := (ordinaryList o.graph owners.value).toFinset.filter fun j => o.capacity j=1 ∧ j.val∉a.ids
  have elig (j) (h : j∈U) : IsOrdinaryEdge o.graph j ∧ o.capacity j=1 := by
    have hi := Finset.mem_filter.mp h
    exact ⟨(ordinaryList_spec j).mp (List.mem_toFinset.mp hi.1),hi.2.1⟩
  let sel := RoundedPositiveCalls.select hn hm o unit S room U elig
  apply a.add_dead sel.retired (fun j hj => sel.safe j hj eu)
  intro j hj
  rw [(elig j (sel.inSet hj)).2]
  decide

/-- State at one actual fork scan. The positive selector runs on this same
state exactly when the scan does not find a fork. -/
structure Site (n m S : ℕ) where
  ha : 2≤n
  hb : 2≤m
  graph : Network n m
  cap : Fin graph.nE → ℕ
  unit : ∀e, cap e≤1
  even : InnerEuler graph cap
  base : ℕ
  pending : List (Fin graph.nV)
  archive : Archive graph cap
  room : ForkTagPotential.size graph cap ≤ S

def Site.scan {S : ℕ} (x : Site n m S) :=
  scanWork (forkPrice (by have := x.ha; omega) (by have := x.hb; omega))
    x.base x.graph x.cap x.pending

def Site.selection {S : ℕ} (x : Site n m S) :=
  match x.scan.value.hit with
  | some _ => 0
  | none => (RoundedPositiveCalls.read x.ha x.hb (output x.graph x.cap x.scan.value.calls)
      x.unit x.even x.archive S (fitSize x.room)).ops

/-- The actual recursive constructors assemble this list inside `Erased`.
It therefore costs no arithmetic or trace storage in the executable. -/
structure Survey (n m S calls forkOps selectorOps : ℕ) where
  sites : Erased (List (Site n m S))
  calls_eq : (sites.out.map (fun x => x.scan.value.calls)).sum = calls
  forks_eq : (sites.out.map (fun x => x.scan.ops)).sum = forkOps
  selector_eq : (sites.out.map Site.selection).sum = selectorOps
  meter : ℕ := 0

private def Survey.stop {S : ℕ} (x : Site n m S) (charge : ℕ) :
    Survey n m S x.scan.value.calls x.scan.ops x.selection :=
  ⟨Erased.mk [x], by simp, by simp, by simp, charge⟩

private def Survey.before {S a b d : ℕ} (x : Site n m S) (later : Survey n m S a b d) (charge : ℕ) :
    Survey n m S (x.scan.value.calls+a) (x.scan.ops+b) (x.selection+d) :=
  ⟨Erased.mk (x::later.sites.out), by simp [later.calls_eq], by simp [later.forks_eq],
    by simp [later.selector_eq], charge+later.meter⟩

/-- Changing only the proved counter identities leaves the physical observations intact. -/
private def Survey.reindex {S a b c d e f : ℕ} (x : Survey n m S a b c)
    (calls : a=d) (forks : b=e) (selector : c=f) : Survey n m S d e f :=
  ⟨x.sites,x.calls_eq.trans calls,x.forks_eq.trans forks,x.selector_eq.trans selector,x.meter⟩

structure Run (G : Network n m) (c : Fin G.nE→ℕ) (k S pending stored : ℕ) (α : ℕ → ℕ → Type) where
  out : TagGridPhase.Report G c k
  batches : ℕ
  finalPotential : ℕ
  finalStored : ℕ
  archiveBound : finalStored≤S
  edits : 2*(out.forks+out.tags)+finalPotential≤ForkTagPotential.size G c
  calls : out.forkCalls≤3*pending+12*out.forks+6*out.tags
  forks : out.forkOps≤out.forkCalls*RoundedPositiveCalls.allowance n m S
  credits : batches+stored≤finalStored+out.tags+1
  selector : out.selectorOps≤batches*RoundedPositiveCalls.visitBudget n m S+(out.tags+1)*setupBudget S
  reads : out.forkReadOps≤out.forks*TagGridPhase.readRate n m k S
  tagReads : out.tagReadOps≤out.tags*TagGridPhase.tagRate n m k S
  leafData : α finalPotential finalStored
  survey : Survey n m S out.forkCalls out.forkOps out.selectorOps

def ActualScore {hn : 2≤n} {hm : 2≤m} {limit maxMass maxScore S pending : ℕ} {start : Prop}
    {α : ℕ→ℕ→Type} (leaf : LeafWithinScore hn hm k limit maxMass maxScore start α)
    {G : Network n m} {c : Fin G.nE→ℕ} (a : Archive G c)
    (r : Run G c k S pending a.ids.card α) : Prop :=
  ∀ claim : ∀ {i j : ℕ}, α i j→ℕ→ℕ→Prop,
    (∀ o b ceiling mass cap shape unit eu base cost closed reason,
      claim (leaf o b ceiling mass cap shape unit eu base cost closed reason).2 b.live.card
        (BridgeMassOrder.score o.graph o.capacity)) →
    ∃ live score, claim r.leafData live score ∧
      r.batches+a.live.card≤4*r.out.forks+r.out.tags+1+live ∧
      2*r.out.forks+r.out.tags+score≤BridgeMassOrder.score G c

private def ActualRank {hn : 2≤n} {hm : 2≤m} {limit maxMass S pending : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop}
    {α : ℕ→ℕ→Type} (leaf : LeafWithinRank hn hm k limit maxMass within start α)
    {G : Network n m} {c : Fin G.nE→ℕ} (a : Archive G c)
    (r : Run G c k S pending a.ids.card α) : Prop :=
  ∀ claim : ∀ {i j : ℕ}, α i j→ℕ→ℕ→Prop,
    (∀ o b ceiling mass cap shape unit eu base cost closed reason,
      claim (leaf o b ceiling mass cap shape unit eu base cost closed reason).2 b.live.card
        (BridgeMassOrder.score o.graph o.capacity)) →
    ∃ live score, claim r.leafData live score ∧
      r.batches+a.live.card≤4*r.out.forks+r.out.tags+1+live ∧
      2*r.out.forks+r.out.tags+score≤BridgeMassOrder.score G c

private abbrev PhaseDriver (hn : 2≤n) (hm : 2≤m) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type}
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S fuel : ℕ) :=
    (G : Network n m) → (c : Fin G.nE→ℕ) → (vs : List (Fin G.nV)) →
    (archive : Archive G c) → (∀e,c e≤1) → InnerEuler G c → (base : ℕ) →
    values (F (by omega : 0<n) (by omega : 0<m)) G c=base →
    Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs →
    ForkTagPotential.size G c≤fuel → ForkTagPotential.size G c≤S → ForkTagPotential.size G c≤limit → ForkTagPotential.mass G c≤maxMass → within G c → (start → FourBound G c) → {r : Run G c k S vs.length archive.ids.card α // ActualRank leaf archive r}

/-- A single fork/tag phase transition with its smaller-fuel continuation. -/
private def advanceObserved (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type} (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
    BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S : ℕ) (fuel : ℕ)
    (recur : PhaseDriver hn hm leaf S fuel) (observe : Site n m S → ℕ) : PhaseDriver hn hm leaf S (fuel+1) := by
    intro G c vs archive unit eu base parent cache room large ceiling mass cap shape
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let q := scanWork (forkPrice pn pm) base G c vs
    have sameScan := (fork_scan pn pm base vs unit large).1
    have scan := (fork_scan pn pm base vs unit large).2
    change q.value=(scanWork (F pn pm) base G c vs).value at sameScan
    change q.ops≤q.value.calls*RoundedPositiveCalls.allowance n m S ∧ q.value.calls+3*q.value.pending.length≤3*vs.length at scan
    have size := fitSize large
    let site : Site n m S := ⟨hn,hm,G,c,unit,eu,base,vs,archive,large⟩
    have siteScan : site.scan=q := rfl
    match hit : q.value.hit with
    | some h =>
      let p := h.split
      have drop := ForkTagPotential.split_drop p
      let pending := nextPending (G:=G) h q.value.pending
      have oldHit := (congrArg Scan.hit sameScan.symm).trans hit
      let child := found pn pm base vs unit h oldHit
      let same := child.trans parent.symm
      let W := values (F pn pm)
      let a := archive.fork p W (fun H => BoundedQuery.exact_value (G:=H) pn pm) (fun H => pinned_minmax H pn pm) same unit
      let measured := recur (queryGraph p) (queryCapacity p) pending a
        (child_unit p unit) (ForkCountRead.innerEuler p eu) base child
        (by simpa only [pending,sameScan] using (cache_of_hit pn pm vs unit parent cache h oldHit)) (by omega) (by omega) (by omega)
        ((Nat.le_add_right _ _).trans ((ForkTagPotential.split_mass p).le.trans mass)) (by
          refine down ?_ cap
          have diff := MixedTreeCredit.fork_score p
          omega) (by
          intro init x ord
          rw [ForkCountRead.degree_at]
          split <;> first | decide | exact shape init x ord)
      let t := measured.val
      let r := t.out
      let physical := ForkCountRead.readWithWork p r.answer.val
      let answer := ForkCountRead.recover p W (fun H => BoundedQuery.exact_value (G:=H) pn pm)
        (fun H => pinned_minmax H pn pm) same r.answer.val r.answer.property
      let out : TagGridPhase.Report G c k := ⟨⟨physical.1,answer.property⟩,ForkCountRead.read_positive p _ r.positive,
        r.forks+1,r.tags,q.value.calls+r.forkCalls,q.ops+r.forkOps,r.selectorOps,
        r.forkReadOps+physical.2,r.tagReadOps⟩
      have ed := t.edits; have calls := t.calls
      have requeue : pending.length≤q.value.pending.length+4 := nextPending_length _ _
      have fee : site.selection=0 := by simp only [Site.selection,siteScan,hit]
      let survey := (Survey.before site t.survey (observe site)).reindex
        (congrArg (·+r.forkCalls) (congrArg (fun x => x.value.calls) siteScan))
        (congrArg (·+r.forkOps) (congrArg (fun x => x.ops) siteScan))
        (by rw [fee,Nat.zero_add] : site.selection+r.selectorOps=r.selectorOps)
      refine ⟨⟨out,t.batches,t.finalPotential,t.finalStored,t.archiveBound,?_,?_,?_,t.credits,t.selector,?_,t.tagReads,t.leafData,survey⟩,?_⟩
      · change 2*(r.forks+1+r.tags)+t.finalPotential≤_
        change 2*(r.forks+r.tags)+t.finalPotential≤_ at ed
        omega
      · change q.value.calls+r.forkCalls≤3*vs.length+12*(r.forks+1)+6*r.tags
        change r.forkCalls≤3*pending.length+12*r.forks+6*r.tags at calls
        omega
      · exact (Nat.add_le_add scan.1 t.forks).trans_eq (Nat.add_mul ..).symm
      · exact (Nat.add_le_add t.reads (forkReadBill p hk unit r size)).trans_eq (Nat.succ_mul ..).symm
      · intro claim endFee
        obtain ⟨live,score,found,tries,smaller⟩ := measured.property (@claim) endFee
        have diff : a.dead.card≤archive.dead.card+4 := Archive.fork_dead archive p W _ _ same unit
        have old := archive.dead_live
        have new := a.dead_live
        change a.dead.card+a.live.card=archive.ids.card at new
        refine ⟨live,score,found,?_,?_⟩
        · change t.batches+a.live.card≤4*r.forks+r.tags+1+live at tries
          change t.batches+archive.live.card≤4*(r.forks+1)+r.tags+1+live
          omega
        · have drop := MixedTreeCredit.fork_score p
          change 2*r.forks+r.tags+score≤BridgeMassOrder.score (queryGraph p) (queryCapacity p) at smaller
          change 2*(r.forks+1)+r.tags+score≤BridgeMassOrder.score G c
          omega
    | none =>
      let o := output G c q.value.calls
      let s := RoundedPositiveCalls.read hn hm o unit eu archive S size
      have fee : site.selection=s.ops := by simp only [Site.selection,siteScan,hit]; rfl
      let closed := closed_of_miss pn pm vs unit parent cache ((congrArg Scan.hit sameScan.symm).trans hit)
      have credits := s.credits
      have fresh : s.batches+archive.live.card≤s.next.live.card+1 := by
        have keep : s.next.dead=archive.dead := read_dead hn hm o unit eu archive S size
        have new := s.next.dead_live
        rw [keep] at new
        have old := archive.dead_live
        omega
      match mark : s.tag with
      | none =>
        let final := leaf o s.next ceiling mass cap shape unit eu base (attained pn pm parent) closed (s.reason mark)
        let out := report final.1
          0 0 q.value.calls q.ops s.ops 0 0
        have endCard : s.next.ids.card≤S := s.next.card_le.trans (show o.graph.nE≤S by change G.nE≤S; omega)
        let survey := (Survey.stop site (observe site)).reindex
          (congrArg (fun x => x.value.calls) siteScan) (congrArg (fun x => x.ops) siteScan) fee
        refine ⟨⟨out,s.batches,ForkTagPotential.size o.graph o.capacity,s.next.ids.card,endCard,
          by change 2*(0+0)+ForkTagPotential.size G c≤ForkTagPotential.size G c;omega,?_,scan.1,?_,?_,
          by exact Nat.zero_le _,by exact Nat.zero_le _,final.2,survey⟩,?_⟩
        · change q.value.calls≤3*vs.length+12*0+6*0
          omega
        · change s.batches+archive.ids.card≤s.next.ids.card+0+1; omega
        · simpa only [out,report,Nat.zero_add,Nat.one_mul] using s.paid
        · intro claim endFee
          refine ⟨s.next.live.card,BridgeMassOrder.score o.graph o.capacity,
            endFee o s.next ceiling mass cap shape unit eu base (attained pn pm parent) closed (s.reason mark),?_,?_⟩
          · change s.batches+archive.live.card≤4*0+0+1+s.next.live.card
            omega
          · change 2*0+0+BridgeMassOrder.score G c≤BridgeMassOrder.score G c
            omega
      | some a =>
        let G' := tagNetwork a.edge a.red a.blue
        let c' := cornerCapacity o.capacity a.edge a.color
        let pending := PureTagResume.queue o.graph a.edge []
        have drop := ForkTagPotential.tag_drop (c:=o.capacity) a.edge a.one a.ordinary a.red a.blue a.color
        change ForkTagPotential.size G' c'+2=ForkTagPotential.size G c at drop
        have old : Cached (PureTagResume.prices pn pm) o.graph o.capacity [] := by
          intro v _ Q
          rw [show PureTagResume.prices pn pm o.graph o.capacity=base from parent]
          exact closed v Q
        have pass := (UnitEdgeDecision.test_correct o.capacity a.edge a.red a.blue a.f _
          (BoundedQuery.exact_value (G:=G') pn pm) (pinned_minmax _ pn pm) a.color).mp a.passed
        have nextMass : ForkTagPotential.mass G' c'≤maxMass := by
          have cut := corner_ordinary_mass o.capacity a.edge a.ordinary a.red a.blue a.color
          rw [ForkTagPotential.mass_eq] at mass ⊢
          change ordinaryMass G' c'+o.capacity a.edge=ordinaryMass G c at cut
          omega
        let updated := s.next.tag a.edge unit a.ordinary a.one a.red a.blue a.f a.priced a.banks a.color pass
        let measured := recur G' c' pending updated (tag_unit a unit) (tag_euler a eu)
          (base+4) (tag_base pn pm parent a)
          (PureTagResume.cached pn pm o.capacity a.edge a.one a.red a.blue a.f a.priced a.banks a.color a.passed [] old)
          (by omega) (by omega) (by omega) nextMass (by
            refine down ?_ cap
            have diff : BridgeMassOrder.score G' c'+1=BridgeMassOrder.score G c :=
              MixedTreeCredit.tag_score a.edge a.one a.ordinary a.red a.blue a.color
            omega) (by
            intro init x ord
            rw [corner_degree _ a.edge a.one a.red a.blue a.color x ord]
            exact shape init x ord)
        let t := measured.val
        let r := t.out
        let restored := CornerCountRead.recover pn pm hk a r.answer
        let out := report restored r.forks (r.tags+1) (q.value.calls+r.forkCalls) (q.ops+r.forkOps)
          (s.ops+r.selectorOps) r.forkReadOps (r.tagReadOps+tagRead a r.answer.val)
        have ed := t.edits; have calls := t.calls; have nextCredit := t.credits
        change 2*(r.forks+r.tags)+t.finalPotential≤ForkTagPotential.size G' c' at ed
        change r.forkCalls≤3*pending.length+12*r.forks+6*r.tags at calls
        have len : pending.length=2 := rfl
        change t.batches+s.next.ids.card≤t.finalStored+r.tags+1 at nextCredit
        let survey := (Survey.before site t.survey (observe site)).reindex
          (congrArg (·+r.forkCalls) (congrArg (fun x => x.value.calls) siteScan))
          (congrArg (·+r.forkOps) (congrArg (fun x => x.ops) siteScan)) (congrArg (·+r.selectorOps) fee)
        refine ⟨⟨out,s.batches+t.batches,t.finalPotential,t.finalStored,t.archiveBound,?_,?_,?_,?_,?_,t.reads,?_,t.leafData,survey⟩,?_⟩
        · change 2*(r.forks+(r.tags+1))+t.finalPotential≤_; omega
        · change q.value.calls+r.forkCalls≤3*vs.length+12*r.forks+6*(r.tags+1); omega
        · exact (Nat.add_le_add scan.1 t.forks).trans_eq (Nat.add_mul ..).symm
        · change s.batches+t.batches+archive.ids.card≤t.finalStored+(r.tags+1)+1
          omega
        · change s.ops+r.selectorOps≤(s.batches+t.batches)*RoundedPositiveCalls.visitBudget n m S+(r.tags+1+1)*setupBudget S
          exact (Nat.add_le_add s.paid t.selector).trans_eq (by dsimp only [r]; ring)
        · have bill := tagReadBill a hk unit r (fitSize (show ForkTagPotential.size G' c'≤S by omega))
          exact (Nat.add_le_add t.tagReads bill).trans_eq (Nat.succ_mul ..).symm

        · intro claim endFee
          obtain ⟨live,score,found,tries,smaller⟩ := measured.property (@claim) endFee
          have diff : updated.dead.card≤s.next.dead.card :=
            s.next.tag_dead pn pm a.edge unit a.ordinary a.one a.red a.blue a.f a.priced a.banks a.color pass
          have old := s.next.dead_live
          have new := updated.dead_live
          change updated.dead.card+updated.live.card=s.next.ids.card at new
          refine ⟨live,score,found,?_,?_⟩
          · change t.batches+updated.live.card≤4*r.forks+r.tags+1+live at tries
            change s.batches+t.batches+archive.live.card≤4*r.forks+(r.tags+1)+1+live
            omega
          · have drop : BridgeMassOrder.score G' c'+1=BridgeMassOrder.score G c :=
              MixedTreeCredit.tag_score a.edge a.one a.ordinary a.red a.blue a.color
            change 2*r.forks+r.tags+score≤BridgeMassOrder.score G' c' at smaller
            change 2*r.forks+(r.tags+1)+score≤BridgeMassOrder.score G c
            omega

private def advance (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type} (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
    BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S : ℕ) (fuel : ℕ)
    (recur : PhaseDriver hn hm leaf S fuel) : PhaseDriver hn hm leaf S (fuel+1) :=
  advanceObserved hn hm hk @down leaf S fuel recur (fun _ => 0)

private def drive (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type} (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
    BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S : ℕ) :
    (fuel : ℕ) → PhaseDriver hn hm leaf S fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs archive unit eu base parent cache room _ _ _ _ _
    exact False.elim (by unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega)
  | succ fuel recur => exact advance hn hm hk @down leaf S fuel recur

/-- A phase with an arbitrary saved worklist and archive at a common
ambient budget S. Every terminal callback receives the exact final archive. -/
def solveWithinScore {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : Run G c k S vs.length archive.ids.card α :=
  (drive (within:=fun H d => BridgeMassOrder.score H d≤BridgeMassOrder.score G c) hn hm hk
    (fun h a => h.trans a) leaf S S G c vs archive unit eu base
    (base_eq (by omega) (by omega) cost) cache room room le_rfl le_rfl le_rfl id).val

theorem solveWithinScore_actual {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : ActualScore leaf archive (solveWithinScore hn hm hk S G c vs archive leaf unit eu base cost cache room) :=
  (drive (within:=fun H d => BridgeMassOrder.score H d≤BridgeMassOrder.score G c) hn hm hk
    (fun h a => h.trans a) leaf S S G c vs archive unit eu base
    (base_eq (by omega) (by omega) cost) cache room room le_rfl le_rfl le_rfl id).property

end Multiflow.DoubleClique.Island.RoundedWarmBatchGrid
