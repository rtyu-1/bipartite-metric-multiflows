import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchPhase
import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit
import Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget

/-! Resume the physical fork queue and price archive without clearing either
one. The observer receives the actual stopping archive. Its dependent
receipt identifies the potential and archive cardinality used at the next
phase, so both credits telescope across cleanup and re-entry. -/
namespace Multiflow.DoubleClique.Island.WarmBatchGrid
open GeneratorAssembly FrozenEdgeArchive FrozenBatchSelector FrozenBatchPhase ForkGridPhase
open PersistentForkLoop ForkValueScan ForkPhaseWork ForkTagPhases OptimizedPricing EdgePriceQuery
open private F attained found child_unit base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private scanWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private report output tag_unit tag_euler tag_base tagRead from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
open private scanBill fitSize forkReadBill tagReadBill from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
variable {n m k : ℕ}

/-- A terminal callback inside a larger terminating schedule can reuse the
exact potential ceiling of the invoking physical graph. -/
abbrev FourBound (G : Network n m) (c : Fin G.nE→ℕ) := ∀ x,CutParity.Ordinary G x → degree G c x≤4

abbrev LeafWithin (hn : 2≤n) (hm : 2≤m) (k limit : ℕ) (start : Prop) (α : ℕ → ℕ → Type) := (o : Output n m) →
  (archive : Archive o.graph o.capacity) →
  ForkTagPotential.size o.graph o.capacity≤limit → (start → FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k × α (ForkTagPotential.size o.graph o.capacity) archive.ids.card

abbrev LeafWithinMass (hn : 2≤n) (hm : 2≤m) (k limit maxMass : ℕ) (start : Prop) (α : ℕ → ℕ → Type) := (o : Output n m) →
  (archive : Archive o.graph o.capacity) →
  ForkTagPotential.size o.graph o.capacity≤limit → ForkTagPotential.mass o.graph o.capacity≤maxMass → (start → FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k × α (ForkTagPotential.size o.graph o.capacity) archive.ids.card

/-- A recursively normalized leaf inherits its actual bridge score from the calling frame. -/
abbrev LeafWithinRank (hn : 2≤n) (hm : 2≤m) (k limit maxMass : ℕ) (within : (H : Network n m) → (Fin H.nE→ℕ) → Prop) (start : Prop) (α : ℕ → ℕ → Type) := (o : Output n m) →
  (archive : Archive o.graph o.capacity) →
  ForkTagPotential.size o.graph o.capacity≤limit → ForkTagPotential.mass o.graph o.capacity≤maxMass →
  within o.graph o.capacity → (start → FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k × α (ForkTagPotential.size o.graph o.capacity) archive.ids.card

abbrev LeafWithinScore (hn : 2≤n) (hm : 2≤m) (k limit maxMass maxScore : ℕ) (start : Prop) (α : ℕ → ℕ → Type) := (o : Output n m) →
  (archive : Archive o.graph o.capacity) →
  ForkTagPotential.size o.graph o.capacity≤limit → ForkTagPotential.mass o.graph o.capacity≤maxMass →
  BridgeMassOrder.score o.graph o.capacity≤maxScore → (start → FourBound o.graph o.capacity) →
  (∀ j,o.capacity j≤1) → InnerEuler o.graph o.capacity → (base : ℕ) →
  (∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*value J) →
  (∀ v,∀ Q : FourFork o.graph o.capacity v,
    queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none) →
  Boundary o → Answer o.graph o.capacity k × α (ForkTagPotential.size o.graph o.capacity) archive.ids.card

structure Run (G : Network n m) (c : Fin G.nE→ℕ) (k S pending stored : ℕ) (α : ℕ → ℕ → Type) where
  out : TagGridPhase.Report G c k
  batches : ℕ
  finalPotential : ℕ
  finalStored : ℕ
  archiveBound : finalStored≤S
  edits : 2*(out.forks+out.tags)+finalPotential≤ForkTagPotential.size G c
  calls : out.forkCalls≤3*pending+12*out.forks+6*out.tags
  forks : out.forkOps≤out.forkCalls*ForkTagPhases.rate S
  credits : batches+stored≤finalStored+out.tags+1
  selector : out.selectorOps≤batches*visitBudget S+(out.tags+1)*setupBudget S
  reads : out.forkReadOps≤out.forks*TagGridPhase.readRate n m k S
  tagReads : out.tagReadOps≤out.tags*TagGridPhase.tagRate n m k S
  leafData : α finalPotential finalStored

/-- Count only retired IDs that are still live. All cardinalities here
occur in propositions and are erased from the physical phase. -/
def LiveCredit {hn : 2≤n} {hm : 2≤m} {limit maxMass S pending : ℕ} {start : Prop}
    {α : ℕ→ℕ→Type} (leaf : LeafWithinMass hn hm k limit maxMass start α)
    {G : Network n m} {c : Fin G.nE→ℕ} (a : Archive G c)
    (r : Run G c k S pending a.ids.card α) : Prop :=
  ∀ X Y : ∀ {i j : ℕ}, α i j→ℕ,
    (∀ o b ceiling mass shape unit eu base cost closed reason,
      X (leaf o b ceiling mass shape unit eu base cost closed reason).2+b.live.card≤
        Y (leaf o b ceiling mass shape unit eu base cost closed reason).2) →
    r.batches+a.live.card+X r.leafData≤4*r.out.forks+r.out.tags+1+Y r.leafData

/-- Both credits belong to the same realized callback and terminal graph. -/
def Actual {hn : 2≤n} {hm : 2≤m} {limit maxMass S pending : ℕ} {start : Prop}
    {α : ℕ→ℕ→Type} (leaf : LeafWithinMass hn hm k limit maxMass start α)
    {G : Network n m} {c : Fin G.nE→ℕ} (a : Archive G c)
    (r : Run G c k S pending a.ids.card α) : Prop :=
  ∀ claim : ∀ {i j : ℕ}, α i j→ℕ→ℕ→Prop,
    (∀ o b ceiling mass shape unit eu base cost closed reason,
      claim (leaf o b ceiling mass shape unit eu base cost closed reason).2 b.live.card
        (BridgeMassOrder.score o.graph o.capacity)) →
    ∃ live score, claim r.leafData live score ∧
      r.batches+a.live.card≤4*r.out.forks+r.out.tags+1+live ∧
      2*r.out.forks+r.out.tags+score≤BridgeMassOrder.score G c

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

private def drive (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type} (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
    BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S : ℕ) :
    (fuel : ℕ) → (G : Network n m) → (c : Fin G.nE→ℕ) → (vs : List (Fin G.nV)) →
    (archive : Archive G c) → (∀e,c e≤1) → InnerEuler G c → (base : ℕ) →
    values (F (by omega : 0<n) (by omega : 0<m)) G c=base →
    Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs →
    ForkTagPotential.size G c≤fuel → ForkTagPotential.size G c≤S → ForkTagPotential.size G c≤limit → ForkTagPotential.mass G c≤maxMass → within G c → (start → FourBound G c) → {r : Run G c k S vs.length archive.ids.card α // ActualRank leaf archive r} := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs archive unit eu base parent cache room _ _ _ _ _
    exact False.elim (by unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega)
  | succ fuel recur =>
    intro G c vs archive unit eu base parent cache room large ceiling mass cap shape
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let q := scanWork (F pn pm) base G c vs
    have scan := scanBill pn pm base vs unit large
    change q.ops≤q.value.calls*ForkTagPhases.rate S ∧ q.value.calls+3*q.value.pending.length≤3*vs.length at scan
    have size := fitSize large
    match hit : q.value.hit with
    | some h =>
      let p := h.split
      have drop := ForkTagPotential.split_drop p
      let pending := nextPending (G:=G) h q.value.pending
      let child := found pn pm base vs unit h hit
      let same := child.trans parent.symm
      let W := values (F pn pm)
      let a := archive.fork p W (fun H => BoundedQuery.exact_value (G:=H) pn pm) (fun H => pinned_minmax H pn pm) same unit
      let measured := recur (queryGraph p) (queryCapacity p) pending a
        (child_unit p unit) (ForkCountRead.innerEuler p eu) base child
        (cache_of_hit pn pm vs unit parent cache h hit) (by omega) (by omega) (by omega)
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
      refine ⟨⟨out,t.batches,t.finalPotential,t.finalStored,t.archiveBound,?_,?_,?_,t.credits,t.selector,?_,t.tagReads,t.leafData⟩,?_⟩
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
      let s := FrozenBatchPhase.read hn hm o unit eu archive S size
      let closed := closed_of_miss pn pm vs unit parent cache hit
      have credits := s.credits
      have fresh : s.batches+archive.live.card≤s.next.live.card+1 := by
        have keep : s.next.dead=archive.dead := Archive.read_dead hn hm o unit eu archive S size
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
        refine ⟨⟨out,s.batches,ForkTagPotential.size o.graph o.capacity,s.next.ids.card,endCard,
          by change 2*(0+0)+ForkTagPotential.size G c≤ForkTagPotential.size G c;omega,?_,scan.1,?_,?_,
          by exact Nat.zero_le _,by exact Nat.zero_le _,final.2⟩,?_⟩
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
        refine ⟨⟨out,s.batches+t.batches,t.finalPotential,t.finalStored,t.archiveBound,?_,?_,?_,?_,?_,t.reads,?_,t.leafData⟩,?_⟩
        · change 2*(r.forks+(r.tags+1))+t.finalPotential≤_; omega
        · change q.value.calls+r.forkCalls≤3*vs.length+12*r.forks+6*(r.tags+1); omega
        · exact (Nat.add_le_add scan.1 t.forks).trans_eq (Nat.add_mul ..).symm
        · change s.batches+t.batches+archive.ids.card≤t.finalStored+(r.tags+1)+1
          omega
        · change s.ops+r.selectorOps≤(s.batches+t.batches)*visitBudget S+(r.tags+1+1)*setupBudget S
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

def solveWithinMass {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinMass hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : Run G c k S vs.length archive.ids.card α :=
  solveWithinScore hn hm hk S G c vs archive (fun o a peak mass _ => leaf o a peak mass)
    unit eu base cost cache room

theorem solveWithinMass_actual {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinMass hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : Actual leaf archive (solveWithinMass hn hm hk S G c vs archive leaf unit eu base cost cache room) :=
  by
    intro claim endFee
    exact solveWithinScore_actual hn hm hk S G c vs archive (fun o a peak mass _ => leaf o a peak mass)
      unit eu base cost cache room (@claim) (fun o a peak mass _ => endFee o a peak mass)

theorem solveWithinMass_live {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinMass hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : LiveCredit leaf archive (solveWithinMass hn hm hk S G c vs archive leaf unit eu base cost cache room) := by
  intro X Y endFee
  let run := solveWithinMass hn hm hk S G c vs archive leaf unit eu base cost cache room
  let claim {i j} (x : α i j) (live _score : ℕ) := X x+live≤Y x
  obtain ⟨live,score,known,tries,_⟩ := solveWithinMass_actual hn hm hk S G c vs archive leaf unit eu base cost cache room
    (@claim) endFee
  change X run.leafData+live≤Y run.leafData at known
  change run.batches+archive.live.card≤4*run.out.forks+run.out.tags+1+live at tries
  change run.batches+archive.live.card+X run.leafData≤4*run.out.forks+run.out.tags+1+Y run.leafData
  omega

/-- Original callback projection for users that do not inspect ordinary mass. -/
def solveWithin {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithin hn hm k (ForkTagPotential.size G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : Run G c k S vs.length archive.ids.card α :=
  solveWithinMass hn hm hk S G c vs archive (fun o a peak _ => leaf o a peak) unit eu base cost cache room

end Multiflow.DoubleClique.Island.WarmBatchGrid
