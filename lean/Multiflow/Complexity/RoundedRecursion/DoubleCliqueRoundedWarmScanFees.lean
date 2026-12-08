import Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds

/-! Charge a scalar backend separately at each actual fork, batch and
geometrically allowed corner call, including unsuccessful probes. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open AlgorithmArithmeticSparse GeneratorAssembly ForkValueScan ForkPhaseWork PersistentForkLoop
open ForkGridPhase RoundedWarmBatchGrid RoundedPositiveCalls PositiveEdgeStep EdgePriceQuery
open FrozenBatchSelector FrozenEdgeArchive OptimizedPricing SelectorPriceVisits
open ScopedFrozenBins.Rounded (LabelFee)
open private scanWork probeWork testWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private ForkPriceVisits.atVertex ForkPriceVisits.testedPairings from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPriceVisits
open private SelectorPriceVisits.logAux SelectorPriceVisits.markEvents SelectorPriceVisits.cornerEvent
  SelectorPriceVisits.aux_charge SelectorPriceVisits.discover_charge SelectorPriceVisits.liveSlots
  SelectorPriceVisits.slots_eligible from Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits
open private testAt from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private output from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
open private fitSize from Multiflow.Complexity.Recursion.DoubleCliqueTagGridBudget
open private forks selections queryOps nonprice from Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds

variable {n m S : ℕ}

private def billed (F : Backend n m) (fee : LabelFee n m) : Backend n m :=
  fun G c => let q := F G c; ⟨q.value,q.ops+fee G c⟩

private theorem tested_value (f : Fin 3 → Work ℕ) (g : Fin 3 → ℕ) (b : ℕ) :
    (testWork b (fun i => ⟨(f i).value,(f i).ops+g i⟩)).value=(testWork b f).value := by
  unfold testWork
  dsimp only
  split <;> try rfl
  split <;> rfl

private theorem probe_value (F : Backend n m) (fee : LabelFee n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    (probeWork (billed F fee) base G c v).value=(probeWork F base G c v).value := by
  unfold probeWork
  cases readFork G c v with
  | none => rfl
  | some D =>
    let X := fun i => D.permuted (permutation i)
    have h := tested_value (fun i => F (queryGraph (X i)) (queryCapacity (X i)))
      (fun i => fee (queryGraph (X i)) (queryCapacity (X i))) base
    simp only [billed]
    rw [h]

private theorem fork_congr (F : Backend n m) (fee : LabelFee n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) :
    (scanWork (billed F fee) base G c vs).value=(scanWork F base G c vs).value ∧
      ForkPriceVisits.visits (billed F fee) base G c vs=ForkPriceVisits.visits F base G c vs := by
  have same (v : Fin G.nV) : ForkPriceVisits.atVertex (billed F fee) base G c v=ForkPriceVisits.atVertex F base G c v := by
    unfold ForkPriceVisits.atVertex
    cases readFork G c v <;> rfl
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [scanWork,ForkPriceVisits.visits,probe_value,same]
    cases (probeWork F base G c v).value.1 <;> simp only [ih.1,ih.2,and_self]

private theorem fork_price (x : RoundedWarmBatchGrid.Site n m S) (fee : LabelFee n m) :
    let F := forkPrice (by have := x.ha; omega) (by have := x.hb; omega)
    let q := scanWork (billed F fee) x.base x.graph x.cap x.pending
    q.value=x.scan.value ∧ q.ops=x.scan.ops+((forks x).map (fun p => fee p.1 p.2)).sum := by
  let F := forkPrice (by have := x.ha; omega : 0<n) (by have := x.hb; omega : 0<m)
  obtain ⟨v,c⟩ := fork_congr F fee x.base x.graph x.cap x.pending
  refine ⟨v,?_⟩
  dsimp only
  rw [(ForkPriceVisits.scan_accounts (billed F fee) x.base x.graph x.cap x.pending).2,c]
  change _=(scanWork F x.base x.graph x.cap x.pending).ops+_
  rw [(ForkPriceVisits.scan_accounts F x.base x.graph x.cap x.pending).2]
  simp only [billed,ForkPriceVisits.priceOf,forks,List.map_map,Function.comp_def]
  generalize ForkPriceVisits.visits F x.base x.graph x.cap x.pending=vs
  change (vs.map (fun t => (F (queryGraph t.split) (queryCapacity t.split)).ops+fee (queryGraph t.split) (queryCapacity t.split))).sum=
    (vs.map (fun t => (F (queryGraph t.split) (queryCapacity t.split)).ops)).sum+
      (vs.map (fun t => fee (queryGraph t.split) (queryCapacity t.split))).sum
  induction vs with
  | nil => rfl
  | cons t vs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private def corner (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (flag : Bool) (fee : LabelFee n m) : Work Bool :=
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  let names := tags hn hm u v
  let red := fun b => (names b).1
  let blue := fun b => (names b).2
  if UnitEdgeDecision.allowed flag u v then
    let q := billed (forkPrice (by omega) (by omega)) fee
      (tagNetwork (G:=o.graph) e red blue) (cornerCapacity (G:=o.graph) o.capacity e flag)
    ⟨decide (bill o.capacity f+4≤q.value),q.ops+2⟩
  else ⟨false,0⟩

private def eventPrice {o : Output n m} (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) (ev : Event o) :=
  ev.charge hn hm + (ev.query.elim 0 (fun q => fee q.1 q.2))

private theorem corner_eq (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (flag : Bool) (fee : LabelFee n m) :
    (corner hn hm o e f flag fee).value=(testAt hn hm o e f (bill o.capacity f) flag).value ∧
    (corner hn hm o e f flag fee).ops=
      ((SelectorPriceVisits.cornerEvent hn hm o e f flag).map (eventPrice (by omega) (by omega) fee)).sum := by
  unfold corner testAt SelectorPriceVisits.cornerEvent attempt
  dsimp only
  split <;> simp_all [billed,forkPrice,eventPrice,Event.charge,Event.query,Nat.add_right_comm]

private instance (v : Multiflow.DoubleClique.Island.Site n m) : Decidable (CoreSite v) := by
  cases v <;> first | exact isTrue (by constructor) | exact isFalse (by intro h; cases h)

private def mark (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (fee : LabelFee n m) : Work Bool := by
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  if CoreSite u ∧ CoreSite v ∧ siteDist u v≠0 then
    let a := corner hn hm o e f true fee
    if a.value then exact ⟨true,3+a.ops⟩ else
      let b := corner hn hm o e f false fee
      exact ⟨b.value,3+a.ops+b.ops⟩
  else exact ⟨false,3⟩

open private colors from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector

private theorem mark_eq (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (f : Pinned o.graph) (fee : LabelFee n m) :
    (mark hn hm o e f fee).value=(marked hn hm o e ord one f).value.isSome ∧
    (mark hn hm o e f fee).ops=
      ((SelectorPriceVisits.markEvents hn hm o e f).map (eventPrice (by omega) (by omega) fee)).sum := by
  classical
  by_cases fit : CoreSite (f.val (o.graph.edge e).1) ∧ CoreSite (f.val (o.graph.edge e).2) ∧
    siteDist (f.val (o.graph.edge e).1) (f.val (o.graph.edge e).2)≠0
  · by_cases a : (testAt hn hm o e f (bill o.capacity f) true).value=true <;>
      by_cases b : (testAt hn hm o e f (bill o.capacity f) false).value=true <;>
      simp [mark,marked,colors,SelectorPriceVisits.markEvents,fit,(corner_eq ..).1,(corner_eq ..).2,a,b,
        eventPrice,Event.query,Event.charge,Nat.add_assoc]
  · simp [mark,marked,SelectorPriceVisits.markEvents,fit,eventPrice,Event.query,Event.charge]


private def batch (fee : LabelFee n m) (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    Work (Option (Exposed o U)) := by
  let d := batchInput o U
  have eq : d=BatchPriceQuery.probe o.capacity U := batchInput_eq o U
  let raw := labels (G:=o.graph) hn hm d
  let report := {raw with ops := raw.ops + fee o.graph d}
  let A := BatchPriceQuery.exposed U report.value
  have min : report.value∈minimizers o.graph (BatchPriceQuery.probe o.capacity U) :=
    eq ▸ labels_minimize hn hm d
  have old := (BatchPriceQuery.batch_correct _ (BoundedQuery.exact_value hn hm) o.capacity U live min).1
  let cost := report.ops+8*(o.graph.nE+1)^2
  if nonempty : A.Nonempty then
    let j := A.min' nonempty
    have mem := Finset.mem_filter.mp (A.min'_mem nonempty)
    exact ⟨some ⟨j,mem.1,report.value,old,mem.2⟩,cost⟩
  else exact ⟨none,cost⟩


private theorem batch_value (fee : LabelFee n m) (hn : 0<n) (hm : 0<m) (o : Output n m)
    (U : Finset (Fin o.graph.nE)) (live : ∀ e∈U,0<o.capacity e) :
    (batch fee hn hm o U live).value=(discover hn hm o U live).value := by
  unfold batch discover
  dsimp only
  split <;> rfl

private theorem batch_fee (fee : LabelFee n m) (hn : 0<n) (hm : 0<m) (o : Output n m)
    (U : Finset (Fin o.graph.nE)) (live : ∀ e∈U,0<o.capacity e) :
    (batch fee hn hm o U live).ops+(3*(o.graph.nE+1)+4)=eventPrice hn hm fee (.batch U) := by
  unfold batch
  dsimp only
  split <;> simp only [eventPrice,Event.charge,Event.query,Option.elim] <;> omega

private def paidAux (hn : 2≤n) (hm : 2≤m) (o : Output n m) (fee : LabelFee n m) :
    (fuel : ℕ) → (U : Finset (Fin o.graph.nE)) → U.card≤fuel →
      (∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) → ℕ
  | 0,_,_,_ => 0
  | fuel+1,U,enough,elig => by
    have live (j) (h : j∈U) : 0<o.capacity j := (elig j h).2 ▸ Nat.zero_lt_one
    let found := batch fee (by omega : 0<n) (by omega : 0<m) o U live
    let visit := found.ops+(3*(o.graph.nE+1)+4)
    match found.value with
    | none => exact visit
    | some item =>
      let j := item.edge
      if CoreSite (item.pin.val (o.graph.edge j).1) ∧ CoreSite (item.pin.val (o.graph.edge j).2) then
        let check := mark hn hm o j item.pin fee
        if check.value then exact visit+check.ops else
          have less := Finset.card_erase_add_one item.inside
          exact visit+check.ops+paidAux hn hm o fee fuel (U.erase j) (by dsimp [j]; omega)
            (fun e he => elig e (Finset.mem_erase.mp he).2)
      else exact visit

private theorem aux_fee (hn : 2≤n) (hm : 2≤m) (o : Output n m) (fee : LabelFee n m)
    (fuel : ℕ) (U : Finset (Fin o.graph.nE)) (enough : U.card≤fuel)
    (elig : ∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :
    paidAux hn hm o fee fuel U enough elig =
      ((SelectorPriceVisits.logAux hn hm o fuel U enough elig).map (eventPrice (by omega) (by omega) fee)).sum := by
  classical
  induction fuel generalizing U with
  | zero => rfl
  | succ fuel ih =>
    simp only [paidAux,SelectorPriceVisits.logAux,batch_value,batch_fee]
    split
    · rename_i miss
      simp only [miss,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
    · rename_i item hit
      simp only [hit]
      split
      · rename_i core
        try simp only [dif_pos core,if_pos core]
        have markedEq := mark_eq hn hm o item.edge (elig _ item.inside).1 (elig _ item.inside).2 item.pin fee
        rw [markedEq.1,markedEq.2]
        cases checked : (marked hn hm o item.edge (elig _ item.inside).1 (elig _ item.inside).2 item.pin).value with
        | some tag => simp only [Option.isSome_some,if_true,dif_pos True.intro,List.map_cons,List.sum_cons]
        | none =>
          have less := Finset.card_erase_add_one item.inside
          have tail := ih (U.erase item.edge) (by omega) (fun e he => elig e (Finset.mem_erase.mp he).2)
          simp only [Option.isSome_none,Bool.false_eq_true,if_false,dif_neg not_false,List.map_append,List.sum_append,List.map_cons,List.sum_cons,tail]
      · rename_i core
        simp only [dif_neg core,if_neg core,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]

private theorem event_total (hn : 0<n) (hm : 0<m) (fee : LabelFee n m) {o : Output n m} (xs : List (Event o)) :
    (xs.map (eventPrice hn hm fee)).sum = (xs.map (Event.charge hn hm)).sum +
      ((xs.filterMap Event.query).map (fun q => fee q.1 q.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons,List.sum_cons,List.filterMap_cons,eventPrice,Event.query,Option.elim,ih] <;> omega

private def paidRead (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (a : Archive o.graph o.capacity) (fee : LabelFee n m) :=
  let U := SelectorPriceVisits.liveSlots o a
  paidAux hn hm o fee U.card U le_rfl (SelectorPriceVisits.slots_eligible o a) +
    ((SparseNewton.Prepared.ownerTable o.graph).ops+12*(o.graph.nE+1)^2)

private theorem read_fee (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (even : InnerEuler o.graph o.capacity) (a : Archive o.graph o.capacity)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) (fee : LabelFee n m) :
    paidRead hn hm o a fee = (RoundedPositiveCalls.read hn hm o unit even a S room).ops +
      (((SelectorPriceVisits.readVisits hn hm o a).filterMap Event.query).map (fun q => fee q.1 q.2)).sum := by
  rw [SelectorPriceVisits.read_charge,paidRead,aux_fee,event_total]
  unfold SelectorPriceVisits.readVisits SelectorPriceVisits.visits
  omega

/-- The metered algorithm runs the same fork probes and, on a miss, the live
positive-edge selector. Each scalar backend invocation charges its callback. -/
def pricedSite (x : RoundedWarmBatchGrid.Site n m S) (fee : LabelFee n m) :=
  let q := scanWork (billed (forkPrice (by have := x.ha; omega) (by have := x.hb; omega)) fee)
    x.base x.graph x.cap x.pending
  q.ops + match q.value.hit with
    | some _ => 0
    | none => paidRead x.ha x.hb (output x.graph x.cap q.value.calls) x.archive fee

theorem pricedSite_fee (x : RoundedWarmBatchGrid.Site n m S) (fee : LabelFee n m) :
    pricedSite x fee = x.scan.ops+x.selection+((queries x).map (fun q => fee q.1 q.2)).sum := by
  obtain ⟨same,charge⟩ := fork_price x fee
  unfold pricedSite
  dsimp only
  rw [same,charge]
  simp only [queries,List.map_append,List.sum_append]
  cases found : x.scan.value.hit with
  | some _ => simp [RoundedWarmBatchGrid.Site.selection,selections,found]
  | none =>
    simp only [RoundedWarmBatchGrid.Site.selection,selections,found]
    rw [read_fee x.ha x.hb (output x.graph x.cap x.scan.value.calls) x.unit x.even x.archive S (fitSize x.room) fee]
    omega

end Multiflow.DoubleClique.Island.RoundedRankedWarm
