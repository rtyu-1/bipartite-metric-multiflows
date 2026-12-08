import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
import Multiflow.Complexity.Arithmetic.DoubleCliqueForkPriceVisits
import Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits
import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites

/-! On a warm frame, read the fork tests followed by the positive-edge
selector exactly when the fork tests miss. The same list includes stages
after a cleanup restarts with a shorter worklist. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open RoundedWarmBatchGrid GeneratorRootBits RecursiveInputRegisters
open SelectorPriceVisits (Query)
open ForkValueScan ForkGridPhase PersistentForkLoop FrozenEdgeArchive OptimizedPricing
open private fitSize from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private output from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase

variable {n m S : ℕ}

private def forks (x : RoundedWarmBatchGrid.Site n m S) : List (Query n m) :=
  (ForkPriceVisits.visits (forkPrice (by have := x.ha; omega) (by have := x.hb; omega))
    x.base x.graph x.cap x.pending).map fun t => ⟨queryGraph t.split,queryCapacity t.split⟩

private noncomputable def selections (x : RoundedWarmBatchGrid.Site n m S) :=
  let o := output x.graph x.cap x.scan.value.calls
  match x.scan.value.hit with
  | some _ => ([] : List (SelectorPriceVisits.Event o))
  | none => SelectorPriceVisits.readVisits x.ha x.hb o x.archive

noncomputable def queries (x : RoundedWarmBatchGrid.Site n m S) : List (Query n m) :=
  forks x ++ (selections x).filterMap SelectorPriceVisits.Event.query

private def queryOps (hn : 0<n) (hm : 0<m) (q : Query n m) :=
  (RoundedScalar.report (G:=q.1) hn hm q.2).ops

private def nonprice {o : PersistentForkLoop.Output n m} : SelectorPriceVisits.Event o → ℕ
  | .mark => 3
  | .batch _ => 8*(o.graph.nE+1)^2+(3*(o.graph.nE+1)+4)
  | .corner _ _ _ _ => 2

private theorem selector_sum {o : PersistentForkLoop.Output n m} (hn : 0<n) (hm : 0<m)
    (xs : List (SelectorPriceVisits.Event o)) :
    (xs.map (SelectorPriceVisits.Event.charge hn hm)).sum =
      ((xs.filterMap SelectorPriceVisits.Event.query).map (queryOps hn hm)).sum + (xs.map nonprice).sum := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    cases e <;> simp only [SelectorPriceVisits.Event.query,SelectorPriceVisits.Event.charge,List.filterMap_cons,
      List.map_cons,List.sum_cons,nonprice,ih,Option.elim,queryOps,RoundedPositiveCalls.labels] <;> omega

def setup (x : RoundedWarmBatchGrid.Site n m S) :=
  if x.scan.value.hit.isSome then 0 else
    (SparseNewton.Prepared.ownerTable x.graph).ops+12*(x.graph.nE+1)^2

/-- Every priced call in the phase counter, in program order, with an
explicit tally for the integer work surrounding the prices. -/
theorem site_charge (x : RoundedWarmBatchGrid.Site n m S) :
    x.scan.ops + x.selection =
      ((queries x).map (queryOps (by have := x.ha;omega) (by have := x.hb;omega))).sum +
        ((selections x).map nonprice).sum + setup x := by
  let pn : 0<n := by have := x.ha; omega
  let pm : 0<m := by have := x.hb; omega
  have scan : x.scan.ops=((forks x).map (queryOps pn pm)).sum := by
    simpa only [forks,List.map_map,Function.comp_def,queryOps,ForkPriceVisits.priceOf,forkPrice] using
      (ForkPriceVisits.scan_accounts (forkPrice pn pm) x.base x.graph x.cap x.pending).2
  rw [scan]
  simp only [queries,List.map_append,List.sum_append]
  cases hit : x.scan.value.hit with
  | some t => simp [RoundedWarmBatchGrid.Site.selection,setup,selections,hit]
  | none =>
    let o := output x.graph x.cap x.scan.value.calls
    let events := SelectorPriceVisits.readVisits x.ha x.hb o x.archive
    have pay := SelectorPriceVisits.read_charge x.ha x.hb o x.unit x.even x.archive S (fitSize x.room)
    have sep := selector_sum pn pm events
    simp only [RoundedWarmBatchGrid.Site.selection,setup,selections,hit,Option.isSome_none,Bool.false_eq_true,if_false]
    change _+(RoundedPositiveCalls.read x.ha x.hb o x.unit x.even x.archive S _).ops =
      _+((events.filterMap SelectorPriceVisits.Event.query).map _).sum+(events.map nonprice).sum+_
    change _ = (events.map (SelectorPriceVisits.Event.charge pn pm)).sum+
      ((SparseNewton.Prepared.ownerTable x.graph).ops+12*(x.graph.nE+1)^2) at pay
    rw [pay,sep]
    omega

private theorem classified (f : RootCall) (x : RoundedWarmBatchGrid.Site f.red f.blue (1+f.graph.nV+11*f.graph.nE))
    (q : Query f.red f.blue) (inside : q∈queries x) : RootProbe f q.1 q.2 := by
  rcases List.mem_append.mp inside with h|h
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact warm_fork_trial x.room x.unit t.split
  · obtain ⟨event,_,eq⟩ := List.mem_filterMap.mp h
    exact after_fork' event eq
where
  after_fork' : ∀ event : SelectorPriceVisits.Event (output x.graph x.cap x.scan.value.calls),
      event.query=some q → RootProbe f q.1 q.2 :=
    fun ev eq => SelectorPriceVisits.after_fork x.room x.unit x.base x.pending ev q eq

/-- A single polynomial bounds every rounded Newton event at every pricing
input recorded inside this actual frame, for both original entry points. -/
theorem original :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ)
      (root : RootCall),
      (root∈generalCalls ha hb G c ∨ ∃ even : InnerEuler G c,
        root∈finishCalls ha hb G c even (RoundedOriginalSolver.certificate ha hb c)) →
      ∀ {f : RootCall}, FrameHistory root f →
      ∀ (vs : List (Fin f.graph.nV)) (archive : Archive f.graph f.capacity) (base : ℕ)
        (cost : ∀ J,Optimal f.graph f.capacity J → (base:ℝ)=2*value J)
        (cache : Cached (PureTagResume.prices (by have := f.largeRed;omega : 0<f.red)
          (by have := f.largeBlue;omega : 0<f.blue)) f.graph f.capacity vs) room leaves,
        let t := surveyed (by have := f.largeRed;omega : 2≤f.red) (by have := f.largeBlue;omega : 2≤f.blue)
          (1+f.graph.nV+11*f.graph.nE) f.graph f.capacity vs archive f.normal base cost cache room leaves
        ∀ q∈t.2.sites.out.flatMap queries, PricingRunWrites.Endpoint q.1 q.2 (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := PricingRunWrites.original
  refine ⟨C,k,?_⟩
  intro a b ha hb G c root first f history vs ar base cost cache room leaves
  dsimp only
  intro q used
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp used
  exact (all ha hb G c).2 root first history (classified f x q inside)

end Multiflow.DoubleClique.Island.RoundedRankedWarm
