import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedRoot
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchPhase
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchSelector
import Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins

/-! The probes used after a fork need an optimal label on a perturbed
integer objective. Different optimal labels may expose different edges.
Recover the witness from its own optimality and use the unique optimum
bill only for the yes/no corner tests. -/

namespace Multiflow.DoubleClique.Island.RoundedPositiveCalls
open EdgePriceQuery PositiveEdgeStep OptimizedPricing OptimizedPricing.SparseNewton PersistentForkLoop
open ForkTagPhases PureTagResume FrozenColorCache FrozenBatchSelector AlgorithmArithmeticSparse
open private colors colors_miss colors_ops active from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector
open private usingLabels usingLabels_correct from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveEdgeStep
open private tryColors unit_corner from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m}

def labels (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Work (Pinned G) :=
  let out := RoundedScalar.report hn hm c
  ⟨out.value.1,out.ops⟩

theorem labels_minimize (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (labels hn hm c).value ∈ minimizers G c := RoundedScalar.label_optimal hn hm c

def attempt (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) : Work Bool :=
  if UnitEdgeDecision.allowed r u v then
    let ans := RoundedScalar.report (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)
    ⟨decide (base+4 ≤ ans.value.2),ans.ops+2⟩
  else ⟨false,0⟩

theorem attempt_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) :
    (attempt hn hm c e u v red blue base r).value =
      UnitEdgeDecision.test (G:=G) u v base (BoundedQuery.value (G:=tagNetwork e red blue) hn hm) c e r := by
  cases ok : UnitEdgeDecision.allowed r u v <;> simp [attempt,UnitEdgeDecision.test,ok,
    RoundedScalar.scalar_value]

private instance (u : Site n m) : Decidable (CoreSite u) := by
  cases u <;> first | exact isTrue (by constructor) | exact isFalse (by intro h; cases h)
private def testAt (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (base : ℕ) :=
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  let names := tags hn hm u v
  attempt (by omega : 0<n) (by omega : 0<m) o.capacity e u v
    (fun b => (names b).1) (fun b => (names b).2) base

def marked (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (f : Pinned o.graph) :
    Work (Option (Tag (by omega : 0<n) (by omega : 0<m) o)) :=
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  if fit : CoreSite u ∧ CoreSite v ∧ siteDist u v ≠ 0 then
    have ne : u ≠ v := fun same => fit.2.2 ((siteDist_eq_zero _ _).2 same)
    let names := tags hn hm u v
    let base := bill o.capacity f
    let chosen := colors (testAt hn hm o e f base)
    let tag (w : {r : Bool // (testAt hn hm o e f base r).value=true}) :
        Tag (by omega : 0<n) (by omega : 0<m) o :=
      ⟨e,one,ord,(fun b => (names b).1),(fun b => (names b).2),f,active f e ne,
        tags_fit hn hm fit.1 fit.2.1 ne,w.val,
        (attempt_value (G:=o.graph) (by omega) (by omega) o.capacity e u v
          (fun b => (names b).1) (fun b => (names b).2) (bill o.capacity f) w.val).symm.trans w.property⟩
    ⟨chosen.value.map tag,chosen.ops+3⟩
  else ⟨none,3⟩

theorem freeze_at (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (eu : InnerEuler o.graph o.capacity)
    (f : Pinned o.graph) (old : f∈minimizers o.graph o.capacity)
    (cores : CoreSite (f.val (o.graph.edge e).1) ∧ CoreSite (f.val (o.graph.edge e).2))
    (pos : 0<edgeLength f e) (missed : (marked hn hm o e ord one f).value=none) :
    Frozen o.capacity e := by
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  have ne : u≠v := fun h => pos.ne' ((siteDist_eq_zero _ _).mpr h)
  have hfit : CoreSite u ∧ CoreSite v ∧ siteDist u v≠0 :=
    ⟨cores.1,cores.2,mt (siteDist_eq_zero _ _).mp ne⟩
  have nothing : (colors (testAt hn hm o e f (bill o.capacity f))).value=none := by
    cases h : (colors (testAt hn hm o e f (bill o.capacity f))).value with
    | none => rfl
    | some w => simp [marked,hfit,h,u,v] at missed
  let red := fun b => (tags hn hm u v b).1
  let blue := fun b => (tags hn hm u v b).2
  let H := tagNetwork e red blue
  let W := prices (by omega : 0<n) (by omega : 0<m) H
  let test := UnitEdgeDecision.test (G:=o.graph) u v (bill o.capacity f) W o.capacity e
  have fail (r : Bool) : test r=false :=
    (attempt_value (G:=o.graph) (by omega) (by omega) o.capacity e u v red blue
      (bill o.capacity f) r).symm.trans (colors_miss (testAt hn hm o e f (bill o.capacity f)) nothing r)
  have stop : UnitEdgeDecision.choose test=none := by simp [UnitEdgeDecision.choose,fail]
  have which := UnitEdgeDecision.choose_correct o.capacity e one ord eu red blue f old
    (active f e ne) (tags_fit hn hm cores.1 cores.2 ne) W (BoundedQuery.exact_value (by omega) (by omega))
    (pinned_minmax _ (by omega) (by omega)) (pinned_minmax _ (by omega) (by omega))
  dsimp only at which
  rw [show UnitEdgeDecision.choose (UnitEdgeDecision.test (G:=o.graph) _ _ (bill o.capacity f) W o.capacity e)=none
    from stop] at which
  intro _ _ F opt _ b
  cases b
  · exact (which F opt).1
  · exact (which F opt).2

/-- Capacity lookup in the vector materialized for a batch price call. -/
def batchInput (o : Output n m) (U : Finset (Fin o.graph.nE)) : Fin o.graph.nE → ℕ :=
  let K := BatchPriceQuery.scale U
  let tab := Vector.ofFn fun i => if i∈U then K*o.capacity i-1 else K*o.capacity i
  fun i => tab[i.val]

theorem batchInput_eq (o : Output n m) (U : Finset (Fin o.graph.nE)) :
    batchInput o U=BatchPriceQuery.probe o.capacity U :=
  funext fun i => Vector.getElem_ofFn i.isLt

def discover (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    Work (Option (Exposed o U)) := by
  let d := batchInput o U
  have eq : d=BatchPriceQuery.probe o.capacity U := batchInput_eq o U
  let report := labels (G:=o.graph) hn hm d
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

theorem discover_stop (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) (miss : (discover hn hm o U live).value=none) :
    ∀ j∈U,¬0<cutLength o.capacity j := by
  let d := batchInput o U
  let rep := labels (G:=o.graph) hn hm d
  let A := BatchPriceQuery.exposed U rep.value
  have empty : A=∅ := by
    by_contra ne
    have h : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr ne
    dsimp only [A,rep,d] at h
    simp only [discover,dif_pos h,reduceCtorEq] at miss
  have eq : d=BatchPriceQuery.probe o.capacity U := batchInput_eq o U
  have min : rep.value∈minimizers o.graph (BatchPriceQuery.probe o.capacity U) :=
    eq ▸ labels_minimize hn hm d
  have gone := (BatchPriceQuery.batch_support _ (BoundedQuery.exact_value hn hm) o.capacity U live min).2.mp empty
  exact fun j mem pos => Finset.not_mem_empty j (gone ▸ (Finset.mem_filter.mpr ⟨mem,pos⟩ : j∈BatchPriceQuery.support o.capacity U))

private def labeled (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (base : ℕ) : Work (Step n m) :=
  if siteDist u v = 0 then ⟨.unpriced,0⟩ else
    let names := tags hn hm u v
    let red := fun b => (names b).1
    let blue := fun b => (names b).2
    let pick := tryColors (attempt (by omega) (by omega) c e u v red blue base)
    ⟨match pick.value with | some r => .pure red blue r | none => .half, pick.ops⟩


private theorem labeled_correct (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ)
    (e : Fin G.nE) (u v : Site n m) (base : ℕ) :
    (labeled hn hm c e u v base).value = usingLabels hn hm c e u v base
      (fun H => BoundedQuery.value (G:=H) (by omega) (by omega)) := by
  by_cases h : siteDist u v=0
  · simp only [labeled,usingLabels,h,if_pos]
  · let red := fun b => (tags hn hm u v b).1
    let blue := fun b => (tags hn hm u v b).2
    let test := attempt (by omega : 0<n) (by omega : 0<m) c e u v red blue base
    have choice : (tryColors test).value = UnitEdgeDecision.choose (fun r => (test r).value) := by
      cases R : (test true).value <;> cases B : (test false).value <;> simp [tryColors,UnitEdgeDecision.choose,R,B]
    simp only [labeled,usingLabels,h,if_false]
    change (match (tryColors test).value with | some r => Step.pure red blue r | none => .half) = _
    rw [choice]
    simp only [test,attempt_value,red,blue]
    cases UnitEdgeDecision.choose (UnitEdgeDecision.test (G:=G) u v base
      (BoundedQuery.value (G:=tagNetwork e red blue) (by omega) (by omega)) c e) <;> rfl

/-- A single edge operation. The perturbed scalar itself is unnecessary:
its witness gives both extremal edge length and an original optimal bill. -/
def edge (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (e : Fin G.nE) : Work (Step n m) :=
  let ds := Vector.ofFn (probe c e)
  let d := fun i : Fin G.nE => ds[i.val]
  let run := labels (by omega : 0<n) (by omega : 0<m) d
  let f := run.value
  let out := labeled hn hm c e (f.val (G.edge e).1) (f.val (G.edge e).2) (bill c f)
  ⟨out.value,run.ops+out.ops+3*G.nE+4⟩

theorem edge_correct (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ)
    (e : Fin G.nE) (one : c e=1) (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v)) :
    PositiveEdgeStep.Correct c e (edge hn hm c e).value := by
  let d := probe c e
  have tab (i : Fin G.nE) : (Vector.ofFn (probe c e))[i.val] = d i := Vector.getElem_ofFn i.isLt
  have tabEq : (fun i : Fin G.nE => (Vector.ofFn (probe c e))[i.val]) = d := funext tab
  let f := (labels (by omega : 0<n) (by omega : 0<m) d).value
  have pert : f ∈ minimizers G d := labels_minimize (by omega) (by omega) d
  obtain ⟨old,highest⟩ := probe_minimizer c e (by omega) (BoundedQuery.labels_minimize (by omega) (by omega) c) pert
  let u := f.val (G.edge e).1
  let v := f.val (G.edge e).2
  have eq := labeled_correct hn hm c e u v (bill c f)
  unfold edge
  dsimp only
  rw [tabEq]
  exact eq ▸ usingLabels_correct hn hm c e one ord eu f old highest
    ⟨core _ old _ ord.1,core _ old _ ord.2⟩ _ (fun H => BoundedQuery.exact_value (G:=H) (by omega) (by omega))
    (fun H => pinned_minmax H (by omega) (by omega))


/-- Arithmetic envelope for the rounded probe, in the lifted graph size. -/
def allowance (n m S : ℕ) :=
  let D := (1+k n m)*S
  100000000128 * D^2 * (D.sqrt+1) * (1+Nat.clog 2 D)^3

private theorem allowance_mono {s t : ℕ} (h : s≤t) : allowance n m s ≤ allowance n m t := by
  let c := 1+k n m
  have d := Nat.mul_le_mul_left c h
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 2)) (Nat.add_le_add_right (Nat.sqrt_le_sqrt d) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 d) 1) 3)

theorem probe_legal (c : Fin G.nE→ℕ) (bound : ∀ i,c i≤4*G.nE+1) :
    ∀ i, c i ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G) := by
  intro i
  apply (bound i).trans
  dsimp only [RawPriceLoop.limit,RawPriceProgress.radius,RawPriceProgress.penalty]
  nlinarith only [Nat.zero_le (2*G.nE*OriginalQueryBudget.rowBudget G*RawPriceProgress.threshold G.nE),
      Nat.zero_le (8*G.nE*(RawPriceProgress.radius G.nE (OriginalQueryBudget.rowBudget G)+1)*(2*G.nE))]

theorem labels_cost (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (bound : ∀ i,c i≤4*G.nE+1) :
    (labels hn hm c).ops ≤ allowance n m (1+G.nV+G.nE) := by
  let D := SparseNewton.QueryBudget.graphSize G
  let T := 1+Nat.clog 2 D
  have work := SparseNewton.Barrier.RoundedWork.original_query_arithmetic G c (probe_legal c bound)
  change (RoundedScalar.report hn hm c).ops ≤ _
  rw [RoundedScalar.charge]
  change _ ≤ 100000000128*D^2*(D.sqrt+1)*T^3
  have scale : D^2 ≤ D^2*(D.sqrt+1)*T^3 :=
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<T by dsimp [T];omega)))
  change _ ≤ 100000000000*D^2*(D.sqrt+1)*T^3 at work
  change _ +128*D^2 ≤ _
  nlinarith only [work,scale]

private theorem attempt_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (e : Fin G.nE) (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) :
    (attempt hn hm c e u v red blue base r).ops ≤ allowance n m (5+G.nV+G.nE)+2 := by
  unfold attempt
  split
  · apply Nat.add_le_add_right
    let H := tagNetwork e red blue
    have cap (i) : cornerCapacity c e r i ≤ 4*H.nE+1 := (unit_corner c unit e r i).trans (by omega)
    have bound := labels_cost (G:=H) hn hm _ cap
    have size : 1+H.nV+H.nE = 5+G.nV+G.nE := by change 1+G.nV+(G.nE+4) = _; omega
    exact bound.trans_eq (congrArg (allowance n m) size)
  · exact Nat.zero_le _

private theorem marked_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ i,o.capacity i≤1)
    (e : Fin o.graph.nE) (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (f : Pinned o.graph) :
    (marked hn hm o e ord one f).ops ≤ 2*(allowance n m (5+o.graph.nV+o.graph.nE)+2)+3 := by
  unfold marked
  dsimp only
  split
  · exact Nat.add_le_add_right (colors_ops _ (fun r => attempt_work _ _ _ unit _ _ _ _ _ _ r)) _
  · dsimp only; omega

private theorem discover_ops (hn : 0<n) (hm : 0<m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (U : Finset (Fin o.graph.nE)) (live : ∀ e∈U,0<o.capacity e) :
    (discover hn hm o U live).ops≤allowance n m (1+o.graph.nV+o.graph.nE)+8*(o.graph.nE+1)^2 := by
  let K := BatchPriceQuery.scale U
  let tab := Vector.ofFn fun i => if i∈U then K*o.capacity i-1 else K*o.capacity i
  let d := fun i : Fin o.graph.nE => tab[i.val]
  have Kmax : K≤4*o.graph.nE+1 := by
    have n : U.card≤o.graph.nE := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
    dsimp only [K,BatchPriceQuery.scale]; omega
  have cap (e : Fin o.graph.nE) : d e≤4*o.graph.nE+1 := by
    change tab[e.val]≤_
    rw [show tab[e.val]=(if e∈U then K*o.capacity e-1 else K*o.capacity e) from Vector.getElem_ofFn e.isLt]
    have := (Nat.mul_le_mul_left K (unit e)).trans_eq (Nat.mul_one _)
    split <;> omega
  have bound := Nat.add_le_add_right (labels_cost (G:=o.graph) hn hm d cap) (8*(o.graph.nE+1)^2)
  unfold discover
  dsimp only
  split <;> exact bound

def visitBudget (n m S : ℕ) := 4*allowance n m (S+4)+12*(S+1)^2+12*S+32

private theorem visit_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    {S : ℕ} (room : 1+o.graph.nV+o.graph.nE≤S) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    let h := discover (by omega : 0<n) (by omega : 0<m) o U live
    h.ops+3*(o.graph.nE+1)+4≤visitBudget n m S ∧
      ∀ j (ord : IsOrdinaryEdge o.graph j) (one : o.capacity j=1) (f : Pinned o.graph),h.ops+(marked hn hm o j ord one f).ops+3*(o.graph.nE+1)+4≤visitBudget n m S := by
  have d := discover_ops (by omega : 0<n) (by omega : 0<m) o unit U live
  have a := allowance_mono (n:=n) (m:=m) (show 1+o.graph.nV+o.graph.nE≤S+4 by omega)
  have b := allowance_mono (n:=n) (m:=m) (show 5+o.graph.nV+o.graph.nE≤S+4 by omega)
  have E : o.graph.nE≤S := by omega
  have sq := Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2
  unfold visitBudget
  dsimp only
  constructor
  · omega
  · intro j ord one f
    have charge := marked_ops hn hm o unit j ord one f
    omega

structure Result (hn : 2≤n) (hm : 2≤m) (o : Output n m) (U : Finset (Fin o.graph.nE)) (S : ℕ) where
  retired : Finset (Fin o.graph.nE)
  tag : Option (TagAt hn hm o)
  noncore : Option (Noncore o)
  batches : ℕ
  ops : ℕ
  inSet : retired⊆U
  safe : ∀ j∈retired,InnerEuler o.graph o.capacity →
    Frozen o.capacity j
  complete : tag=none → noncore=none → ∀ j∈U,0<cutLength o.capacity j → j∈retired
  batch_le : batches≤retired.card+1
  paid : ops≤batches*visitBudget n m S

/-- Every unsuccessful positive test erases the slot before issuing the
next batch. Both the final all-zero visit and the final hit are charged. -/
def selectAux (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ j,o.capacity j≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    (fuel : ℕ) → (U : Finset (Fin o.graph.nE)) → U.card≤fuel →
      (∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) → Result hn hm o U S
  | 0,U,enough,_ => by
    have empty : U=∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    exact ⟨∅,none,none,0,0,fun _ h => h,by simp,by simp,by simp,by simp⟩
  | fuel+1,U,enough,elig => by
    have live' (j) (h : j∈U) : 0<o.capacity j := (elig j h).2 ▸ Nat.zero_lt_one
    let found := discover (by omega : 0<n) (by omega : 0<m) o U live'
    have bounds := visit_ops hn hm o unit room U live'
    let overhead :=  3*(o.graph.nE+1)+4
    match hit : found.value with
    | none =>
      exact ⟨∅,none,none,1,found.ops+overhead,by simp,by simp,
        fun _ _ j mem pos => (discover_stop (by omega) (by omega) o U live' hit j mem pos).elim,
        by simp,by simpa [overhead,Nat.add_assoc] using bounds.1⟩
    | some item =>
      let j := item.edge
      have eligible := elig j item.inside
      by_cases core : CoreSite (item.pin.val (o.graph.edge j).1) ∧ CoreSite (item.pin.val (o.graph.edge j).2)
      case neg =>
        exact ⟨∅,none,some ⟨j,eligible,item.pin,item.cheapest,item.positive,core⟩,1,found.ops+overhead,
          by simp,by simp,by simp,by simp,by simpa [overhead,Nat.add_assoc] using bounds.1⟩
      let tested := marked hn hm o j eligible.1 eligible.2 item.pin
      match passed : tested.value with
      | some a => exact ⟨∅,some a,none,1,found.ops+tested.ops+overhead,by simp,by simp,by simp,
          by simp,by simpa [overhead,Nat.add_assoc] using bounds.2 j eligible.1 eligible.2 item.pin⟩
      | none =>
        let V := U.erase j
        have inside : j∈U := item.inside
        have small : V.card≤fuel := by have := Finset.card_erase_add_one inside; dsimp only [V]; omega
        let tail := selectAux hn hm o unit S room fuel V small (fun v hv => elig v (Finset.mem_erase.mp hv).2)
        have fresh : j∉tail.retired := fun mem => Finset.not_mem_erase j U (tail.inSet mem)
        have size := Finset.card_insert_of_not_mem fresh
        refine ⟨insert j tail.retired,tail.tag,tail.noncore,tail.batches+1,found.ops+tested.ops+overhead+tail.ops,
          ?_,?_,?_,?_,?_⟩
        · intro z h
          rcases Finset.mem_insert.mp h with rfl|hm
          · exact inside
          · exact (Finset.mem_erase.mp (tail.inSet hm)).2
        · intro z h eu
          rcases Finset.mem_insert.mp h with rfl|hz
          · exact freeze_at hn hm o j eligible.1 eligible.2 eu item.pin item.cheapest core item.positive passed
          · exact tail.safe z hz eu
        · intro no regular z hz pos
          by_cases same : z=j
          · exact Finset.mem_insert.mpr (.inl same)
          · exact Finset.mem_insert.mpr (.inr (tail.complete no regular z (Finset.mem_erase.mpr ⟨same,hz⟩) pos))
        · rw [size]
          exact Nat.add_le_add_right tail.batch_le 1
        · have step := bounds.2 j eligible.1 eligible.2 item.pin
          calc
            found.ops+tested.ops+overhead+tail.ops ≤ visitBudget n m S+tail.batches*visitBudget n m S :=
              Nat.add_le_add (by simpa only [overhead,Nat.add_assoc] using step) tail.paid
            _ = _ := by ring

def select (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ j,o.capacity j≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) (U : Finset (Fin o.graph.nE))
    (elig : ∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :=
  selectAux hn hm o unit S room U.card U le_rfl elig



open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-- Replace the lifted size by the physical vertex and edge count.
Only logarithmic factors arise from the binary terminal coordinates. -/
theorem allowance_physical (G : Network n m) (S : ℕ) (room : 1+G.nV+G.nE≤S) :
    allowance n m S ≤ 100000000128*2048*S^2*(S.sqrt+1)*(1+Nat.clog 2 S)^6 := by
  let L := 1+Nat.clog 2 S
  let D := (1+k n m)*S
  have pos : 1≤S := by omega
  have lp : 1≤L := Nat.le_add_right 1 _
  have sum : n+m≤S := by have := SparseNewton.QueryBudget.terminal_count G; omega
  have lg (u : ℕ) (h : u≤S) : u.log2≤Nat.clog 2 S := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 S)
  have lanes : 1+k n m ≤ 4*L := by
    have a := lg n (by omega); have b := lg m (by omega); dsimp only [k,L]; omega
  have lanes' : 1+k n m ≤ 8*S := by
    have a := Nat.log2_le_self n; have b := Nat.log2_le_self m; dsimp only [k]; omega
  have cap : D≤4*L*S := Nat.mul_le_mul_right S lanes
  have cap' : D ≤ 2^3*S^2*1^0 := (Nat.mul_le_mul_right S lanes').trans_eq (by ring)
  have dlog := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial D S 1 3 2 0 cap'
  have logs : 1+Nat.clog 2 D ≤ 4*L := by dsimp only [L]; omega
  have root : D.sqrt+1 ≤ 2*L*(S.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    have l2 : L≤L^2 := by simpa [pow_two] using Nat.mul_le_mul_left L lp
    have cmp := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 4 l2)
    have sharp := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' S) (by positivity : 0<4*L^2)
    nlinarith only [cap,cmp,sharp]
  change 100000000128*D^2*(D.sqrt+1)*(1+Nat.clog 2 D)^3 ≤ 100000000128*2048*S^2*(S.sqrt+1)*L^6
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)) root)
    (Nat.pow_le_pow_left logs 3)).trans_eq (by ring)

end Multiflow.DoubleClique.Island.RoundedPositiveCalls


namespace Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded

open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase GeneratorAssembly AlgorithmArithmeticSparse LiveCore
open private one from Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
open private gather rows_eq Fold.rows Fold.setupOps Fold.childOps Fold.restoreOps from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {V : Validity n m} [Hereditary V]
/-- A fee on the actual shared minimizer query of a disconnected component.
The ordinary solver uses the zero observation. -/
abbrev LabelFee (n m : ℕ) := (H : Network n m) → (Fin H.nE→ℕ) → ℕ

private def splitWithin (hn : 0<n) (hm : 0<m)
    (finish : ConnectedUnder n m k V) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c) (extra : ℕ := 0) : Work (Answer G c k) := by
  let bins := OrdinaryBins.prepare G c
  let B := bins.value
  let shared := RoundedPositiveCalls.labels hn hm c
  let price := {shared with ops:=shared.ops+extra}
  let pin : price.value∈minimizers G c := RoundedPositiveCalls.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off bound
  let solved := gather B a B.ids
  let good := (B.assemble hn hm price.value pin (fun q => (a q).answer)).property
  exact ⟨⟨Fold.rows solved,(rows_eq hn hm B price.value pin a B.ids) ▸ good⟩,
    bins.ops+price.ops+Fold.setupOps solved+Fold.childOps solved+Fold.restoreOps solved⟩

/-- Keep the physical graph for the connected shortcut and split disconnected
ordinary graphs into their disjoint live bins. -/
private def noDirect (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (off : NoSleeves.NoDirect c)
    (bound : V G c) (fee : LabelFee n m := fun _ _ => 0) : Work (Answer G c k) :=
  let check := FrozenConnectivity.measured G
  let out := if hit : check.value=true then
    finish G c base old off ((FrozenConnectivity.check_iff c (fun i => by rw [old.one]; decide)).mp
      ((FrozenConnectivity.measured_eq G).symm.trans hit)) bound
  else splitWithin hn hm finish base old off bound (fee G c)
  ⟨out.value,check.ops+out.ops⟩

/-- Peel direct edges once. Every invoked compact connected child's mass is
bounded by the initial physical input, including graphs with parallel edges. -/
def runUnder (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedUnder n m k V) (valid : V G c)
    (fee : LabelFee n m := fun _ _ => 0) : Work (Answer G c k) :=
  let first := DirectPeel.prepare G c k
  let a := first.value
  let second := prepare G a.capacity
  let T := second.value
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  have bound : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le valid)
  let solved := noDirect hn hm finish (base-2*a.gain) child (T.retainedNoDirect a.noDirect) bound fee
  ⟨a.recover hn hm hk (T.recover hn hm solved.value),
    first.ops+second.ops+DirectWork.cutCharge T old.cut+solved.ops+DirectWork.restoreCharge solved.value.val⟩

def runWithinMass (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithin n m k (ForkTagPotential.mass G c)) :
    Work (Answer G c k) :=
  runUnder hn hm hk G c base old finish (Nat.le_refl _)

end Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded
