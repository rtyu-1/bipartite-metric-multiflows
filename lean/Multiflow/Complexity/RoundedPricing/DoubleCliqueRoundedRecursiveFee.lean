import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmDispatch
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits

/-! Whole-tree substitution for the rounded driver. A frame receives a live
recursive continuation; the root opens its scalar query once before entering
that continuation. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

open AlgorithmArithmeticSparse OptimizedPricing GeneratorRootBits BridgeMassOrder ScopedFrozenBins
open ScopedFrozenBins.Rounded
open PersistentForkLoop FrozenEdgeArchive
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits
variable {root : RootCall} {N f : ℕ}

abbrev FrameBody (root : RootCall) (N : ℕ) :=
  ∀ {f : ℕ} (p : Invocation root N (f+1)), FrameContinuation root N f →
    Work (UnitCleanup.Rows p.frame.graph p.frame.capacity 2)

/-- Pass the full measured child input to the recursive continuation. -/
def atInvocation (next : FrameContinuation root N f) (p : Invocation root N f) :=
  next p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity p.frame.normal p.seed p.short p.room p.history

def recurseFrames (body : FrameBody root N) : (f : ℕ) → FrameContinuation root N f
  | 0, _, _, _, _, _, _, _, _, short, _, _ => False.elim (by omega)
  | f+1, a, b, ha, hb, G, c, shape, seed, short, room, history =>
    body ⟨⟨a,b,ha,hb,G,c,shape⟩,seed,short,room,history⟩ (@recurseFrames (@body) f)

def actual (centers : MixedSharp.Classification) (p : Invocation root N f) :=
  atInvocation (@continuation root N f (@centers)) p

theorem actual_survey (centers : MixedSharp.Classification) (p : Invocation root N (f+1)) :
    actual (@centers) p = ⟨(survey (@centers) p).1,(survey (@centers) p).2.ops⟩ :=
  drive_eq (@centers) p

/-- A reached-only, single-frame substitution rule suffices for the root.
This form allows an observer to ignore every potential child whose one-tick
probe fails to change the parent's actual component bill. -/
theorem recurse_reached (centers : MixedSharp.Classification) (body : FrameBody root N)
    {total : ℕ} (start : Invocation root N total)
    (localRule : ∀ {q} (p : Invocation root N (q+1)), Reached (@centers) start p →
      ∀ next : FrameContinuation root N q,
        (∀ child, Step (@centers) p child → atInvocation (@next) child=actual (@centers) child) →
        body p (@next)=actual (@centers) p) :
    ∀ {q} (p : Invocation root N q), Reached (@centers) start p →
      atInvocation (@recurseFrames root N (@body) q) p=actual (@centers) p := by
  intro q
  induction q with
  | zero => intro p; have := p.short; omega
  | succ q ih =>
    intro p seen
    exact localRule p seen (@recurseFrames root N (@body) q)
      (fun child step => ih child (.bridge seen step))

/-- If all typed child histories are certified, no reachability decision is
needed when the continuation is substituted. -/
theorem recurse_all (centers : MixedSharp.Classification) (body : FrameBody root N)
    (localRule : ∀ {q} (p : Invocation root N (q+1)), body p (@continuation root N q (@centers))=actual (@centers) p) :
    ∀ {q} (p : Invocation root N q), atInvocation (@recurseFrames root N (@body) q) p=actual (@centers) p := by
  intro q
  induction q with
  | zero => intro p; have := p.short; omega
  | succ q ih =>
    intro p
    have children : @recurseFrames root N (@body) q = @continuation root N q (@centers) := by
      funext a b ha hb G c normal seed short room history
      exact ih ⟨⟨a,b,ha,hb,G,c,normal⟩,seed,short,room,history⟩
    change body p (@recurseFrames root N (@body) q)=_
    rw [children]
    exact localRule p

abbrev PriceFee := ∀ {a b : ℕ}, (H : Network a b) → (Fin H.nE→ℕ) → ℕ

/-- The opening query and its queue setup, with a fee charged on the
original scalar call. The seed itself is exactly the one passed to solve. -/
def opening (r : RootCall) (fee : PriceFee) :
    Work (BridgeGateQueue.Seed (by have := r.largeRed; omega) (by have := r.largeBlue; omega) r.graph r.capacity) :=
  let pn : 0<r.red := by have := r.largeRed; omega
  let pm : 0<r.blue := by have := r.largeBlue; omega
  let price := RoundedScalar.report pn pm r.capacity
  let seed : BridgeGateQueue.Seed pn pm r.graph r.capacity :=
    ⟨List.finRange r.graph.nV,price.value.2,fun v gone => (gone (List.mem_finRange v)).elim,
      attained pn pm ((RoundedScalar.scalar_value pn pm r.capacity).symm : _=price.value.2)⟩
  (⟨seed,(price.ops+fee r.graph r.capacity)+(2*r.graph.nV+8)⟩ : Work _)

theorem opening_fee (r : RootCall) (fee : PriceFee) :
    let init := initialSeed (by have := r.largeRed; omega) (by have := r.largeBlue; omega) r.graph r.capacity
    (opening r (@fee)).value=init.value ∧ (opening r (@fee)).ops=init.ops+fee r.graph r.capacity := by
  refine ⟨rfl,?_⟩
  dsimp only [opening,initialSeed]
  omega

def solveFrames (r : RootCall) (fee : PriceFee) (body : FrameBody r (GeneratorChannels.inputSize r.graph)) :
    Work (ForkGridPhase.Answer r.graph r.capacity 2) :=
  let init := opening r (@fee)
  let start : Invocation r (GeneratorChannels.inputSize r.graph) (r.graph.nV+11*r.graph.nE+1) :=
    ⟨r,init.value,initial_short _ _ r.normal,RecursivePriceScope.root_frame _ _ r.normal.1,.root⟩
  let tree := atInvocation (@recurseFrames r (GeneratorChannels.inputSize r.graph) (@body) _ ) start
  ⟨⟨tree.value.paths,tree.value.optimal⟩,init.ops+tree.ops⟩

private theorem sameWork {α : Type} {x y : Work α} (v : x.value=y.value) (o : x.ops=y.ops) : x=y := by
  cases x; cases y; simp_all

theorem solveFrames_eq (centers : MixedSharp.Classification) (r : RootCall) (fee : PriceFee)
    (body : FrameBody r (GeneratorChannels.inputSize r.graph)) (first : fee r.graph r.capacity=0)
    (tree : atInvocation (@recurseFrames r (GeneratorChannels.inputSize r.graph) (@body) _) (initial r)=actual (@centers) (initial r)) :
    solveFrames r (@fee) (@body)=solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal := by
  let a := initial r
  have eq := tree.trans (actual_survey (@centers) a)
  have baseline := solve_survey (@centers) r
  have init := (opening_fee r (@fee)).2
  rw [first,Nat.add_zero] at init
  apply sameWork
  · apply Subtype.ext
    change (atInvocation (@recurseFrames r _ (@body) _) a).value.paths=_
    exact (congrArg (fun w : Work (UnitCleanup.Rows r.graph r.capacity 2) => w.value.paths) eq).trans baseline.1.symm
  · change (opening r (@fee)).ops+(atInvocation (@recurseFrames r _ (@body) _) a).ops=_
    rw [init,congrArg Work.ops eq]
    exact baseline.2.symm

abbrev ComponentFee (root : RootCall) (N : ℕ) :=
  ∀ {f : ℕ} (p : Invocation root N (f+1)), LeafVisit p.frame.red p.frame.blue → ℕ

/-- Real bin labels and real connected calls are marked inside every frame,
including frames recursively submitted by the bridge. -/
def dispatchFrame (centers : MixedSharp.Classification) (fee : PriceFee) (mark : ComponentFee root N) : FrameBody root N :=
  fun p next =>
    let hn := p.frame.largeRed
    let hm := p.frame.largeBlue
    let G := p.frame.graph
    let c := p.frame.capacity
    let leaves := frameLeaves (@centers) hn hm G c p.frame.normal p.short p.room p.history (@next)
    let finish := RoundedRankedWarm.markedFinish (by omega) (by omega) G c leaves (fun H d => fee H d) (mark p)
    let out := RoundedRankedWarm.surveyedWith (by omega) (by omega) (1+G.nV+11*G.nE) G c p.seed.vs
      (Archive.empty G c) p.frame.normal p.seed.base p.seed.cost p.seed.cache
      (ForkTagPotential.unit_bound G c p.frame.normal.1) finish
    ⟨out.1,out.2.ops⟩

theorem dispatchFrame_fee (centers : MixedSharp.Classification) (p : Invocation root N (f+1))
    (fee : PriceFee) (mark : ComponentFee root N) :
    let out := dispatchFrame (@centers) (@fee) (@mark) p (@continuation root N f (@centers))
    let real := actual (@centers) p
    let last := endpoint (@centers) p
    out.value=real.value ∧ out.ops=real.ops+sharedCharge 2 last.graph last.cap (fun H d => fee H d)+
      ((components (@centers) p).map (mark p)).sum := by
  let hn := p.frame.largeRed
  let hm := p.frame.largeBlue
  let G := p.frame.graph
  let c := p.frame.capacity
  let leaves := frameLeaves (@centers) hn hm G c p.frame.normal p.short p.room p.history (@continuation root N f (@centers))
  have eq := RoundedRankedWarm.surveyed_dispatch_exact (by omega) (by omega) (1+G.nV+11*G.nE) G c p.seed.vs
    (Archive.empty G c) p.frame.normal p.seed.base p.seed.cost p.seed.cache (ForkTagPotential.unit_bound G c p.frame.normal.1)
    leaves (fun H d => fee H d) (mark p)
  dsimp only
  rw [actual_survey]
  exact ⟨eq.1,eq.2.2.2⟩

/-- If each local mark vanishes at its actual call, the whole measured run
equals the public solver, including its opening cost. The connected list is
the ordered list, so the argument also covers repeated component invocations. -/
theorem dispatch_solve_zero (centers : MixedSharp.Classification) (r : RootCall)
    (fee : PriceFee) (mark : ComponentFee r (GeneratorChannels.inputSize r.graph)) (first : fee r.graph r.capacity=0)
    (quiet : ∀ {f} (p : Invocation r (GeneratorChannels.inputSize r.graph) (f+1)),
      let e := endpoint (@centers) p
      sharedCharge 2 e.graph e.cap (fun H d => fee H d)=0 ∧ ∀ x∈components (@centers) p, mark p x=0) :
    solveFrames r (@fee) (@dispatchFrame r _ (@centers) (@fee) (@mark))=
      solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal := by
  apply solveFrames_eq (@centers) r (@fee) _ first
  apply recurse_all
  intro q p
  have eq := dispatchFrame_fee (@centers) p (@fee) (@mark)
  have all := quiet p
  have zero : ((components (@centers) p).map (mark p)).sum=0 := by
    apply List.sum_eq_zero_iff.mpr
    intro n mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    exact all.2 x hit
  exact sameWork eq.1 (eq.2.trans (by simp only [all.1,zero,Nat.add_zero]))

noncomputable def badFee (W : ℕ) : PriceFee := by
  classical
  exact fun {_ _} H d => if PricingRunWrites.Endpoint H d W then 0 else 1

/-- Scalar fees listed by one baseline frame, in order and with multiplicity. -/
noncomputable def listedFee (centers : MixedSharp.Classification) (p : Invocation root N (f+1)) (fee : PriceFee) :=
  ((frameQueries (centers:=@centers) p).map (fun q => fee q.graph q.capacity)).sum

/-- The local condition needed to substitute all recursively metered children.
A concrete adapter may compute the local fees at the primitive calls; the
statement compares its result with the independent list of that frame. -/
def FrameDifferential (centers : MixedSharp.Classification) (fee : PriceFee) (body : FrameBody root N) : Prop :=
  ∀ {f} (p : Invocation root N (f+1)),
    let observed := body p (@continuation root N f (@centers))
    let real := actual (@centers) p
    observed.value=real.value ∧ observed.ops=real.ops+listedFee (@centers) p (@fee)

def ScopeAt (r : RootCall) (W : ℕ) : Prop :=
  ∀ {frame : RootCall}, RecursiveInputRegisters.FrameHistory r frame → ∀ {a b : ℕ} {H : Network a b} {d},
    RecursiveInputRegisters.RootProbe frame H d → PricingRunWrites.Endpoint H d W

theorem original_scope :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ) (r : RootCall),
      (r∈generalCalls ha hb G c ∨ ∃ h : InnerEuler G c,
        r∈finishCalls ha hb G c h (RoundedOriginalSolver.certificate ha hb c)) →
      ScopeAt r (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,ok⟩ := PricingRunWrites.original
  exact ⟨C,k,fun ha hb G c r used => (ok ha hb G c).2 r used⟩

theorem bad_listed_zero (centers : MixedSharp.Classification) (p : Invocation root N (f+1)) {W : ℕ}
    (safe : ScopeAt root W) : listedFee (@centers) p (@badFee W)=0 := by
  apply List.sum_eq_zero_iff.mpr
  intro n mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact if_pos (safe p.history q.valid)

/-- Apply a frame's fee identity to the real fuel recursion. All of the
smaller evaluators agree before invoking that identity at the parent. -/
theorem solve_bad_zero (centers : MixedSharp.Classification) (r : RootCall) {W : ℕ}
    (safe : ScopeAt r W) (body : FrameBody r (GeneratorChannels.inputSize r.graph))
    (measure : FrameDifferential (@centers) (@badFee W) (@body)) :
    solveFrames r (@badFee W) (@body) = solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal := by
  apply solveFrames_eq (@centers) r (@badFee W) _ (if_pos (safe .root .opening))
  apply recurse_all
  intro q p
  have eq := measure p
  exact sameWork eq.1 (eq.2.trans (by rw [bad_listed_zero (@centers) p safe, Nat.add_zero]))

open private binLabel from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits

/-- Opening and all disconnected-bin scalar reads have zero out-of-scope
charges in the actual recursively re-entered dispatcher. -/
theorem dispatch_bad_zero (centers : MixedSharp.Classification) (r : RootCall) {W : ℕ} (safe : ScopeAt r W) :
    solveFrames r (@badFee W) (@dispatchFrame r _ (@centers) (@badFee W) (fun {_} _ _ => 0))=
      solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal := by
  apply dispatch_solve_zero (@centers) r (@badFee W) _ (if_pos (safe .root .opening))
  intro f p
  refine ⟨?_,fun _ _ => rfl⟩
  let e := endpoint (@centers) p
  let entries := binLabel (centers:=@centers) p
  have eq : sharedCharge 2 e.graph e.cap (fun H d => badFee W H d)=
      (entries.map (fun q => badFee W q.graph q.capacity)).sum := by
    dsimp only [sharedCharge,entries,binLabel,e]
    split <;> simp_all
  rw [eq]
  apply List.sum_eq_zero_iff.mpr
  intro z mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact if_pos (safe p.history q.valid)

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
