import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! Feed successful physical positive-edge tests directly to the persistent
fork loop. The selected label and color are saved in the tag, so producing
its certificate does not repeat either bounded solve. -/
namespace Multiflow.DoubleClique.Island.PositiveTagSelector
open EdgePriceQuery PositiveEdgeStep PositiveSweepWork OptimizedPricing
open ForkTagPhases PersistentForkLoop PureTagResume AlgorithmArithmeticSparse
open private labelsReport labels_cost allowance_mono attempt attempt_value attempt_work
  ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private work_spec run_unit phase_drop next_drop from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

variable {n m : ℕ}

private instance (u : Site n m) : Decidable (CoreSite u) := by
  cases u <;> first | exact isTrue (by constructor) | exact isFalse (by intro h; cases h)

/-- Short-circuit red, then blue. The proof refers to the value already read. -/
private def colors (test : Bool → Work Bool) : Work (Option {r : Bool // (test r).value=true}) :=
  let a := test true
  if h : a.value=true then ⟨some ⟨true,h⟩,a.ops⟩ else
    let b := test false
    if k : b.value=true then ⟨some ⟨false,k⟩,a.ops+b.ops⟩ else ⟨none,a.ops+b.ops⟩

private theorem colors_ops (test : Bool → Work Bool) {B : ℕ} (le : ∀ r, (test r).ops≤B) :
    (colors test).ops ≤ 2*B := by
  have := le true
  have := le false
  unfold colors
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

private theorem colors_miss (test : Bool → Work Bool) (h : (colors test).value=none) (r : Bool) :
    (test r).value=false := by
  cases a : (test true).value <;> cases b : (test false).value <;> cases r <;>
    simp_all [colors]

private theorem active {G : Network n m} (f : Pinned G) (e : Fin G.nE)
    (ne : f.val (G.edge e).1 ≠ f.val (G.edge e).2) : 0<lengthOf (G:=G) f.val e := by
  have h := Nat.pos_of_ne_zero (mt (siteDist_eq_zero _ _).mp ne)
  change 0 < (siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) : ℝ)/2
  exact div_pos (by exact_mod_cast h) (by norm_num)

private def testAt (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (base : ℕ) :=
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  let names := tags hn hm u v
  attempt (by omega : 0<n) (by omega : 0<m) o.capacity e u v
    (fun b => (names b).1) (fun b => (names b).2) base

private def marked (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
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

private theorem marked_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ i,o.capacity i≤1)
    (e : Fin o.graph.nE) (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (f : Pinned o.graph) :
    (marked hn hm o e ord one f).ops ≤ 2*(allowance (5+o.graph.nV+o.graph.nE)+2)+3 := by
  unfold marked
  dsimp only
  split
  · exact Nat.add_le_add_right (colors_ops _ (fun r => attempt_work _ _ _ unit _ _ _ _ _ _ r)) _
  · dsimp only; omega

/-- One vector of perturbed capacities, one label witness, at most two corner
tests. Skip dead or nonunit physical edge slots before solving. -/
def candidate (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) : Work (Option (Tag (by omega : 0<n) (by omega : 0<m) o)) :=
  if one : o.capacity e=1 then
    let d := Vector.ofFn (EdgePriceQuery.probe o.capacity e)
    let price := labelsReport (by omega : 0<n) (by omega : 0<m) (G:=o.graph) (fun i => d[i.val])
    let hit := marked hn hm o e ord one price.value
    ⟨hit.value,price.ops+hit.ops+3*o.graph.nE+5⟩
  else ⟨none,1⟩

theorem candidate_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ i,o.capacity i≤1)
    (e : Fin o.graph.nE) (ord : IsOrdinaryEdge o.graph e) :
    (candidate hn hm o e ord).ops ≤ edgeBudget o.graph+4 := by
  unfold candidate
  split
  · next one =>
    let d := Vector.ofFn (EdgePriceQuery.probe o.capacity e)
    let cap := fun i : Fin o.graph.nE => d[i.val]
    have tab (i : Fin o.graph.nE) : cap i=EdgePriceQuery.probe o.capacity e i := Vector.getElem_ofFn i.isLt
    have small (i : Fin o.graph.nE) : cap i≤4*o.graph.nE+1 := by
      rw [tab]
      have := unit i
      have := e.isLt
      unfold EdgePriceQuery.probe
      split <;> omega
    let price := labelsReport (by omega : 0<n) (by omega : 0<m) (G:=o.graph) cap
    have label := (labels_cost (by omega : 0<n) (by omega : 0<m) cap small).trans
      (allowance_mono (show 1+o.graph.nV+o.graph.nE≤5+o.graph.nV+o.graph.nE by omega))
    have hits := marked_ops hn hm o unit e ord one price.value
    change price.ops+(marked hn hm o e ord one price.value).ops+3*o.graph.nE+5 ≤ _
    change price.ops ≤ _ at label
    unfold edgeBudget
    omega
  · dsimp only; omega

private def scan {α β : Type} (inspect : α → Work (Option β)) : List α → Work (Option β)
  | [] => ⟨none,0⟩
  | x::xs =>
    let h := inspect x
    match h.value with
    | some y => ⟨some y,h.ops+1⟩
    | none => let t := scan inspect xs; ⟨t.value,h.ops+1+t.ops⟩

private theorem scan_ops {α β : Type} (inspect : α → Work (Option β)) (xs : List α)
    {B : ℕ} (le : ∀ x, (inspect x).ops≤B) : (scan inspect xs).ops ≤ xs.length*(B+1) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have := le x
    simp only [scan,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

private theorem scan_miss {α β : Type} (inspect : α → Work (Option β)) (xs : List α)
    (h : (scan inspect xs).value=none) : ∀ x ∈ xs, (inspect x).value=none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases atX : (inspect x).value with
    | some y => simp [scan,atX] at h
    | none =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ht
      · exact atX
      · exact ih (by simpa [scan,atX] using h) a ht

/-- Full positive-edge scan. Each ordinary edge gets its eligibility proof
from the shared owner table, with no per-edge terminal search. -/
def sweep (hn : 2≤n) (hm : 2≤m) (o : Output n m) :=
  let owners := SparseNewton.Prepared.ownerTable o.graph
  let es := ordinaryList o.graph owners.value
  let hit := scan (fun x : {e // e ∈ es} =>
    candidate hn hm o x.val ((ordinaryList_spec x.val).mp x.property)) es.attach
  (⟨hit.value,owners.ops+3*o.graph.nE+hit.ops⟩ :
    Work (Option (Tag (by omega : 0<n) (by omega : 0<m) o)))

theorem sweep_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ i,o.capacity i≤1) :
    (sweep hn hm o).ops ≤ o.graph.nV*(n+m)+3*o.graph.nE+o.graph.nE*(edgeBudget o.graph+5) := by
  let es := ordinaryList o.graph (SparseNewton.Prepared.owners o.graph)
  let inspect := fun x : {e // e ∈ es} => candidate hn hm o x.val ((ordinaryList_spec x.val).mp x.property)
  have budget := scan_ops inspect es.attach (fun x => candidate_ops hn hm o unit x.val _)
  have len : es.attach.length≤o.graph.nE := by
    rw [List.length_attach]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  exact Nat.add_le_add (Nat.add_le_add_right (SparseNewton.Prepared.owner_table_ops o.graph) _)
    (budget.trans (Nat.mul_le_mul_right _ len))

theorem sweep_miss (hn : 2≤n) (hm : 2≤m) (o : Output n m) (h : (sweep hn hm o).value=none)
    (e : Fin o.graph.nE) (ord : IsOrdinaryEdge o.graph e) : (candidate hn hm o e ord).value=none := by
  let es := ordinaryList o.graph (SparseNewton.Prepared.owners o.graph)
  let inspect := fun x : {j // j ∈ es} => candidate hn hm o x.val ((ordinaryList_spec x.val).mp x.property)
  let x : {j // j ∈ es} := ⟨e,(ordinaryList_spec e).mpr ord⟩
  exact scan_miss inspect es.attach h x (List.mem_attach ..)

/-- On a normalized core, a failed physical candidate on a positive-price
edge certifies both half shares in every optimum. -/
theorem candidate_half (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (eu : InnerEuler o.graph o.capacity)
    (core : ∀ f ∈ minimizers o.graph o.capacity, CoreSite (f.val (o.graph.edge e).1) ∧
      CoreSite (f.val (o.graph.edge e).2))
    (positive : 0<cutLength o.capacity e) (no : (candidate hn hm o e ord).value=none) :
    ∀ F : Stock o.graph, Optimal o.graph o.capacity F →
      tagColorLoad F e (fun p => terminalBlue p.src) false=1/2 ∧
      tagColorLoad F e (fun p => terminalBlue p.src) true=1/2 := by
  let d := EdgePriceQuery.probe o.capacity e
  let f := (labelsReport (by omega : 0<n) (by omega : 0<m) (G:=o.graph) d).value
  have eq : (fun i : Fin o.graph.nE => (Vector.ofFn (EdgePriceQuery.probe o.capacity e))[i.val]) = d :=
    funext fun i => Vector.getElem_ofFn i.isLt
  have min : f ∈ minimizers o.graph d := BoundedQuery.labels_minimize (by omega) (by omega) d
  obtain ⟨old,high⟩ := probe_minimizer o.capacity e (by omega)
    (BoundedQuery.labels_minimize (by omega) (by omega) o.capacity) min
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  have ne : u≠v := by
    intro same
    have zero : edgeLength f e=0 := (siteDist_eq_zero _ _).2 same
    apply positive.ne'
    apply (cutLength_zero_iff o.capacity e).2
    intro g hg
    exact (siteDist_eq_zero _ _).mp (Nat.eq_zero_of_le_zero ((high g hg).trans_eq zero))
  have cores := core _ old
  have missed : (marked hn hm o e ord one f).value=none := by
    simpa only [candidate,dif_pos one,eq] using no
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
  exact which

/-- Active ordinary slots supplied to the batch price query. -/
def frozenInput (o : Output n m) : Finset (Fin o.graph.nE) :=
  (ordinaryList o.graph (SparseNewton.Prepared.owners o.graph)).toFinset.filter fun e => 0<o.capacity e

def frozenBoundary (hn : 0<n) (hm : 0<m) (o : Output n m) :=
  BoundedQuery.scan hn hm o.capacity (frozenInput o)

theorem frozenBoundary_spec (hn : 0<n) (hm : 0<m) (o : Output n m) :
    (frozenBoundary hn hm o).1 = BatchPriceQuery.support o.capacity (frozenInput o) ∧
    (frozenBoundary hn hm o).2 ≤ (frozenBoundary hn hm o).1.card+1 := by
  have h := BoundedQuery.scan_correct hn hm o.capacity (frozenInput o) (fun e he => (Finset.mem_filter.mp he).2)
  exact ⟨h.1,h.2.trans_eq (by rw [frozenBoundary,h.1])⟩

/-- A batch exposing no positive price discards every remaining zero-price
edge together. The final boundary pass is made only at the frozen leaf. -/
def frozenEdges (hn : 0<n) (hm : 0<m) (o : Output n m) :=
  let found := (frozenBoundary hn hm o).1
  (List.finRange o.graph.nE).filter fun e => decide (e ∈ found)

theorem frozen_of_miss (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (normal : UnitFour o.graph o.capacity)
    (core : ∀ f ∈ minimizers o.graph o.capacity, ∀ v, (∀ s,v≠o.graph.terminal s) → CoreSite (f.val v))
    (miss : (sweep hn hm o).value=none) :
    PositiveSweep.Correct o.capacity (.frozen (frozenEdges (by omega) (by omega) o)) := by
  let edges := frozenEdges (by omega : 0<n) (by omega : 0<m) o
  have mem (e : Fin o.graph.nE) : e∈edges ↔
      IsOrdinaryEdge o.graph e ∧ 0<o.capacity e ∧ 0<cutLength o.capacity e := by
    simp only [edges,frozenEdges,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
      (frozenBoundary_spec (by omega : 0<n) (by omega : 0<m) o).1,
      BatchPriceQuery.support,frozenInput,Finset.mem_filter,List.mem_toFinset,ordinaryList_spec,and_assoc]
  have eu : InnerEuler o.graph o.capacity := by
    intro v hv; rw [normal.2 v hv]; exact ⟨2,rfl⟩
  have half (F : Stock o.graph) (opt : Optimal o.graph o.capacity F) : PositiveSweep.HalfOn F edges := by
    intro e he
    obtain ⟨ord,cap,positive⟩ := (mem e).mp he
    exact candidate_half hn hm o e ord (Nat.le_antisymm (normal.1 e) cap) eu
      (fun f hf => ⟨core f hf _ ord.1,core f hf _ ord.2⟩) positive (sweep_miss hn hm o miss e ord) F opt
  obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price o.capacity (pinned_minmax _ (by omega) (by omega))
  exact ⟨mem,half,F,best,half F best,slack⟩

abbrev eligibleState (hn : 2≤n) (hm : 2≤m) := State (by omega : 0<n) (by omega : 0<m)

abbrev selector (hn : 2≤n) (hm : 2≤m) : Select (by omega : 0<n) (by omega : 0<m) :=
  fun s => (sweep hn hm s.out).value

/-- Record selector costs at the instant each choice is made. Replaying
the trace would run the expensive selector again. -/
def drive (hn : 2≤n) (hm : 2≤m) :
    ℕ → eligibleState hn hm → Work (Trace (by omega : 0<n) (by omega : 0<m))
  | 0,s => ⟨.stop s,0⟩
  | k+1,s =>
    let q := sweep hn hm s.out
    match q.value with
    | none => ⟨.stop s,q.ops⟩
    | some a =>
      let tail := drive hn hm k (s.next a)
      ⟨.tag s a tail.value,q.ops+tail.ops⟩

theorem drive_value (hn : 2≤n) (hm : 2≤m) (k : ℕ) (s : eligibleState hn hm) :
    (drive hn hm k s).value = ForkTagPhases.drive (selector hn hm) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases p : (sweep hn hm s.out).value <;> simp [drive,ForkTagPhases.drive,selector,p,ih]

def scanBudget (S : ℕ) := S*S+3*S+S*(3*allowance (S+4)+3*S+13)

/-- Uniform allowance for a single sweep on any physical output, including
outputs produced by a separate constructive fork-lifting recursion. -/
theorem sweep_budget_of_size (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    {S : ℕ} (size : 1+o.graph.nV+o.graph.nE≤S) : (sweep hn hm o).ops≤scanBudget S := by
  have v : o.graph.nV≤S := by omega
  have e : o.graph.nE≤S := by omega
  have t := (SparseNewton.QueryBudget.terminal_count o.graph).trans v
  have b := allowance_mono (show 5+o.graph.nV+o.graph.nE≤S+4 by omega)
  apply (sweep_ops hn hm o unit).trans
  apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul v t) (Nat.mul_le_mul_left 3 e))
  apply Nat.mul_le_mul e
  unfold edgeBudget
  omega

private theorem sweep_budget (hn : 2≤n) (hm : 2≤m) (s : eligibleState hn hm) {S : ℕ}
    (room : s.potential≤S) : (sweep hn hm s.out).ops≤scanBudget S := by
  have u : ∀ e,s.out.capacity e≤1 := by
    rw [(work_spec s le_rfl).1]
    exact run_unit _ _ _ _ _ _ s.unit
  have cap := phase_drop s
  have size : 1+s.out.graph.nV+s.out.graph.nE≤S := by
    change (1+s.out.graph.nV+s.out.graph.nE+2*(∑ e,s.out.capacity e)+
      8*ForkTagPotential.mass _ _) + 2*s.out.edits.length ≤ s.potential at cap
    omega
  exact sweep_budget_of_size hn hm s.out u size

theorem drive_ops (hn : 2≤n) (hm : 2≤m) (k : ℕ) (s : eligibleState hn hm) {S : ℕ}
    (room : s.potential≤S) :
    (drive hn hm k s).ops ≤ ((drive hn hm k s).value.report.tags+1)*scanBudget S := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have charge := sweep_budget hn hm s room
    cases p : (sweep hn hm s.out).value with
    | none => simpa only [drive,p,Trace.report,Nat.zero_add,Nat.one_mul] using charge
    | some a =>
      have drop := phase_drop s
      have tag := next_drop s a
      have rec := ih (s.next a) (by omega)
      simp only [drive,p,Trace.report]
      exact (Nat.add_le_add charge rec).trans_eq (by ring)

def run (hn : 2≤n) (hm : 2≤m) (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1) :=
  drive hn hm (1+G.nV+11*G.nE) (initial (by omega : 0<n) (by omega : 0<m) G c unit)

/-- No caller-supplied tag selector. The last unsuccessful positive sweep
is charged along with every sweep returning a tag. The two terms count fork
pricing and edge selection on the same execution. -/
theorem run_spec (hn : 2≤n) (hm : 2≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ i,c i≤1) :
    let result := run hn hm G c unit
    let r := initializedReport result.value
    let S := 1+G.nV+11*G.nE
    (sweep hn hm result.value.lastPhase.out).value=none ∧
      ForkTagPotential.size r.last.graph r.last.capacity+2*(r.forks+r.tags) ≤ ForkTagPotential.size G c ∧
      r.ops+result.ops ≤ 11520000000*S^3*(S.sqrt+1)*(1+Nat.clog 2 S)^4+(r.tags+1)*scanBudget S := by
  let S := 1+G.nV+11*G.nE
  let s := initial (by omega : 0<n) (by omega : 0<m) G c unit
  have hval : (run hn hm G c unit).value =
      ForkTagPhases.execute (by omega : 0<n) (by omega : 0<m) G c unit (selector hn hm) :=
    drive_value hn hm S s
  obtain ⟨stop,_,drops,_,_,forks⟩ := execute_spec (by omega : 0<n) (by omega : 0<m)
    G c unit (selector hn hm)
  rw [←hval] at stop drops forks
  have edges := drive_ops hn hm S s (S:=S) (ForkTagPotential.unit_bound G c unit)
  exact ⟨stop,drops,Nat.add_le_add forks edges⟩

/-- A stopped Euler core supplies exactly the half-shared frozen boundary
required by the frozen-block decomposition. -/
theorem frozen_leaf (hn : 2≤n) (hm : 2≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (unit : ∀ i,c i≤1) :
    let o := (run hn hm G c unit).value.lastPhase.out
    UnitFour o.graph o.capacity →
    (∀ f ∈ minimizers o.graph o.capacity, ∀ v, (∀ s,v≠o.graph.terminal s) → CoreSite (f.val v)) →
    PositiveSweep.Correct o.capacity (.frozen (frozenEdges (by omega) (by omega) o)) := by
  dsimp only
  intro normal core
  exact frozen_of_miss hn hm _ normal core (run_spec hn hm G c unit).1

end Multiflow.DoubleClique.Island.PositiveTagSelector
