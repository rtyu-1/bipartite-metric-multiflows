import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
import Multiflow.Complexity.Recursion.DoubleCliquePersistentCost

/-! The post-fork edge sweep obtains the price and its maximizing labels
from a single perturbed bounded solve. The same label bills the parent and
supplies both tagged gates. The scan stops on a pure recursive child. -/
namespace Multiflow.DoubleClique.Island.PositiveSweepWork
open EdgePriceQuery PositiveEdgeStep OptimizedPricing Multiflow.AlgorithmArithmeticSparse
open private usingLabels usingLabels_correct from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveEdgeStep
variable {n m : ℕ} {G : Network n m}

def allowance (s : ℕ) := 1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4

private theorem allowance_mono {s t : ℕ} (h : s ≤ t) : allowance s ≤ allowance t := by
  unfold allowance
  gcongr
  · exact Nat.sqrt_le_sqrt h
  · exact Nat.clog_mono_right 2 h

private def labelsReport (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : Work (Pinned G) :=
  let p := BoundedQuery.runPrices d (BoundedQuery.upper d) (BoundedQuery.le_upper d)
  ⟨p.value.witness hn hm d,p.ops+128*(SparseNewton.QueryBudget.graphSize G)^2⟩

private theorem labels_cost (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ)
    (cap : ∀ e, d e ≤ 4*G.nE+1) :
    (labelsReport hn hm d).ops ≤ allowance (1+G.nV+G.nE) :=
  BoundedQuery.scalarReport_physical hn hm d cap

private theorem unit_corner (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1) (e : Fin G.nE) (r : Bool)
    (i : Fin (G.nE+4)) : cornerCapacity c e r i ≤ 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [cornerCapacity,Fin.addCases_left]; split <;> first | exact unit _ | decide
  · simp only [cornerCapacity,Fin.addCases_right]
    cases r <;> fin_cases j <;> decide

private def attempt (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) : Work Bool :=
  if UnitEdgeDecision.allowed r u v then
    let ans := BoundedQuery.scalarReport (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)
    ⟨decide (base+4 ≤ ans.value),ans.ops+2⟩
  else ⟨false,0⟩

private theorem attempt_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) :
    (attempt hn hm c e u v red blue base r).value =
      UnitEdgeDecision.test (G:=G) u v base
        (BoundedQuery.value (G:=tagNetwork e red blue) hn hm) c e r := by
  cases ok : UnitEdgeDecision.allowed r u v <;> simp [attempt,UnitEdgeDecision.test,ok,
    BoundedQuery.scalarReport_value]

private theorem attempt_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (e : Fin G.nE) (u v : Site n m) (red : Bool → Fin n) (blue : Bool → Fin m) (base : ℕ) (r : Bool) :
    (attempt hn hm c e u v red blue base r).ops ≤ allowance (5+G.nV+G.nE)+2 := by
  unfold attempt
  split
  · apply Nat.add_le_add_right
    let H := tagNetwork e red blue
    have cap (i) : cornerCapacity c e r i ≤ 4*H.nE+1 := (unit_corner c unit e r i).trans (by omega)
    have bound := BoundedQuery.scalarReport_physical (G:=H) hn hm _ cap
    have size : 1+H.nV+H.nE = 5+G.nV+G.nE := by change 1+G.nV+(G.nE+4) = _; omega
    exact bound.trans_eq (congrArg allowance size)
  · exact Nat.zero_le _

private def tryColors (test : Bool → Work Bool) : Work (Option Bool) :=
  let red := test true
  if red.value then ⟨some true,red.ops⟩ else
    let blue := test false
    ⟨if blue.value then some false else none,red.ops+blue.ops⟩

private theorem try_spec (test : Bool → Work Bool) (B : ℕ) (cap : ∀ r, (test r).ops ≤ B) :
    (tryColors test).value = UnitEdgeDecision.choose (fun r => (test r).value) ∧
    (tryColors test).ops ≤ 2*B := by
  cases h : (test true).value <;> simp [tryColors,h,UnitEdgeDecision.choose]
  · have := cap true; have := cap false; omega
  · have := cap true; omega

private def labeled (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (base : ℕ) : Work (Step n m) :=
  if siteDist u v = 0 then ⟨.unpriced,0⟩ else
    let names := tags hn hm u v
    let red := fun b => (names b).1
    let blue := fun b => (names b).2
    let pick := tryColors (attempt (by omega) (by omega) c e u v red blue base)
    ⟨match pick.value with | some r => .pure red blue r | none => .half, pick.ops⟩

private theorem labeled_spec (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (e : Fin G.nE) (u v : Site n m) (base : ℕ) :
    (labeled hn hm c e u v base).value = usingLabels hn hm c e u v base
      (fun H => BoundedQuery.value (G:=H) (by omega) (by omega)) ∧
    (labeled hn hm c e u v base).ops ≤ 2*(allowance (5+G.nV+G.nE)+2) := by
  by_cases h : siteDist u v = 0
  · simp [labeled,usingLabels,h]
  · let red := fun b => (tags hn hm u v b).1
    let blue := fun b => (tags hn hm u v b).2
    let test := attempt (by omega : 0<n) (by omega : 0<m) c e u v red blue base
    obtain ⟨val,ops⟩ := try_spec test _ (attempt_work (by omega) (by omega) c unit e u v red blue base)
    simp only [labeled,usingLabels,h,if_false]
    refine ⟨?_,ops⟩
    change (match (tryColors test).value with | some r => Step.pure red blue r | none => .half) = _
    rw [val]
    simp only [test,attempt_value,red,blue]
    cases UnitEdgeDecision.choose (UnitEdgeDecision.test (G:=G) u v base
      (BoundedQuery.value (G:=tagNetwork e red blue) (by omega) (by omega)) c e) <;> rfl

/-- A single edge operation. The perturbed scalar itself is unnecessary:
its witness gives both extremal edge length and an original optimal bill. -/
def edge (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (e : Fin G.nE) : Work (Step n m) :=
  let ds := Vector.ofFn (probe c e)
  let d := fun i : Fin G.nE => ds[i.val]
  let run := labelsReport (by omega : 0<n) (by omega : 0<m) d
  let f := run.value
  let out := labeled hn hm c e (f.val (G.edge e).1) (f.val (G.edge e).2) (bill c f)
  ⟨out.value,run.ops+out.ops+3*G.nE+4⟩

def edgeBudget (G : Network n m) := 3*allowance (5+G.nV+G.nE)+3*G.nE+8

theorem edge_spec (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (e : Fin G.nE) (one : c e=1) (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v)) :
    PositiveEdgeStep.Correct c e (edge hn hm c e).value ∧ (edge hn hm c e).ops ≤ edgeBudget G := by
  let d := probe c e
  have tab (i : Fin G.nE) : (Vector.ofFn (probe c e))[i.val] = d i := Vector.getElem_ofFn i.isLt
  have tabEq : (fun i : Fin G.nE => (Vector.ofFn (probe c e))[i.val]) = d := funext tab
  let f := (labelsReport (by omega : 0<n) (by omega : 0<m) d).value
  have pert : f ∈ minimizers G d := BoundedQuery.labels_minimize (by omega) (by omega) d
  obtain ⟨old,highest⟩ := probe_minimizer c e (by omega) (BoundedQuery.labels_minimize (by omega) (by omega) c) pert
  let u := f.val (G.edge e).1
  let v := f.val (G.edge e).2
  obtain ⟨eq,work⟩ := labeled_spec hn hm c unit e u v (bill c f)
  unfold edge
  dsimp only
  rw [tabEq]
  refine ⟨eq ▸ usingLabels_correct hn hm c e one ord eu f old highest
    ⟨core _ old _ ord.1,core _ old _ ord.2⟩ _ (fun H => BoundedQuery.exact_value (G:=H) (by omega) (by omega))
    (fun H => pinned_minmax H (by omega) (by omega)),?_⟩
  have cap (i : Fin G.nE) : d i ≤ 4*G.nE+1 := by
    have sz := e.isLt
    have oi := unit i
    unfold d probe
    split <;> omega
  have l := (labels_cost (by omega : 0<n) (by omega : 0<m) d cap).trans
    (allowance_mono (show 1+G.nV+G.nE ≤ 5+G.nV+G.nE by omega))
  change _ + (labeled hn hm c e u v (bill c f)).ops + _ + _ ≤ _
  unfold edgeBudget
  omega

private def prepend (e : Fin G.nE) : PositiveSweep.Result G → PositiveSweep.Result G
  | .recurse child => .recurse child
  | .frozen es => .frozen (e::es)

private def scan (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) :
    List (Fin G.nE) → Work (PositiveSweep.Result G)
  | [] => ⟨.frozen [],0⟩
  | e::es =>
    if c e = 0 then
      let tail := scan hn hm c es
      ⟨tail.value,tail.ops+1⟩
    else
      let step := edge hn hm c e
      match step.value with
      | .pure red blue corner => ⟨.recurse ⟨e,red,blue,corner⟩,step.ops+1⟩
      | .half =>
        let tail := scan hn hm c es
        ⟨prepend e tail.value,step.ops+tail.ops+1⟩
      | .unpriced =>
        let tail := scan hn hm c es
        ⟨tail.value,step.ops+tail.ops+1⟩

private def Partial (c : Fin G.nE → ℕ) (es : List (Fin G.nE)) : PositiveSweep.Result G → Prop
  | .recurse child => PositiveSweep.Correct c (.recurse child)
  | .frozen xs => (∀ e, e ∈ xs ↔ e ∈ es ∧ 0 < c e ∧ 0 < cutLength c e) ∧
      ∀ F, Optimal G c F → PositiveSweep.HalfOn F xs

private theorem omitEdge (c : Fin G.nE → ℕ) (e : Fin G.nE) (es : List (Fin G.nE))
    (r : PositiveSweep.Result G) (p : Partial c es r) (miss : c e = 0 ∨ cutLength c e = 0) :
    Partial c (e::es) r := by
  cases r with
  | recurse child => exact p
  | frozen xs =>
    obtain ⟨matched,half⟩ := p
    refine ⟨fun j => ?_,half⟩
    rw [matched,List.mem_cons]
    by_cases eq : j=e
    · subst j; rcases miss with h|h <;> simp [h]
    · simp [eq]

private theorem addEdge (c : Fin G.nE → ℕ) (e : Fin G.nE) (es : List (Fin G.nE))
    (r : PositiveSweep.Result G) (p : Partial c es r) (pos : 0<c e)
    (half : PositiveEdgeStep.Correct c e .half) : Partial c (e::es) (prepend e r) := by
  cases r with
  | recurse child => exact p
  | frozen xs =>
    obtain ⟨matched,old⟩ := p
    refine ⟨fun j => ?_,?_⟩
    · simp only [List.mem_cons,matched]
      by_cases eq : j=e
      · subst j; simp [pos,half.1]
      · simp [eq]
    · intro F best a mem
      rcases List.mem_cons.mp mem with rfl|ht
      · exact half.2 F best
      · exact old F best a ht

private theorem scan_spec (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1)
    (eu : InnerEuler G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v))
    (es : List (Fin G.nE)) (ordinary : ∀ e ∈ es, IsOrdinaryEdge G e) :
    Partial c es (scan hn hm c es).value ∧ (scan hn hm c es).ops ≤ es.length*(edgeBudget G + 1) := by
  induction es with
  | nil => simp [scan,Partial,PositiveSweep.HalfOn]
  | cons e es ih =>
    obtain ⟨tail,time⟩ := ih (fun a ha => ordinary a (List.mem_cons_of_mem _ ha))
    have ord := ordinary e List.mem_cons_self
    simp only [scan,List.length_cons,Nat.succ_mul]
    by_cases zero : c e = 0
    · simpa only [zero,if_pos rfl] using And.intro (omitEdge c e es _ tail (.inl zero))
        (show (scan hn hm c es).ops+1 ≤ es.length*(edgeBudget G+1)+(edgeBudget G+1) by omega)
    · have one : c e=1 := by have := unit e; omega
      obtain ⟨ok,cost⟩ := edge_spec hn hm c unit e one ord eu core
      simp only [if_neg zero]
      cases pick : (edge hn hm c e).value with
      | pure red blue corner =>
        refine ⟨⟨ord,one,pick ▸ ok⟩,?_⟩
        change _ + 1 ≤ _
        omega
      | half =>
        exact ⟨addEdge c e es _ tail (by omega) (pick ▸ ok),by dsimp only; omega⟩
      | unpriced =>
        exact ⟨omitEdge c e es _ tail (.inr (show PositiveEdgeStep.Correct c e .unpriced from pick ▸ ok)),by dsimp only; omega⟩

/-- The ordinary-vertex lookup uses one shared terminal-owner table. -/
private def ordinaryList (G : Network n m) (tab : Vector (Option (Terminal n m)) G.nV) :=
  (List.finRange G.nE).filter fun e => tab[(G.edge e).1.val].isNone && tab[(G.edge e).2.val].isNone

private theorem ordinaryList_spec (e : Fin G.nE) :
    e ∈ ordinaryList G (SparseNewton.Prepared.owners G) ↔ IsOrdinaryEdge G e := by
  simp only [ordinaryList,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    Option.isNone_iff_eq_none,SparseNewton.Prepared.owner_none,not_exists,IsOrdinaryEdge]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨fun t eq => a t eq.symm,fun t eq => b t eq.symm⟩

def run (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) : Work (PositiveSweep.Result G) :=
  let tab := SparseNewton.Prepared.ownerTable G
  let out := scan hn hm c (ordinaryList G tab.value)
  ⟨out.value,tab.ops+3*G.nE+out.ops⟩

/-- Every returned recursive child or frozen edge has the physical sweep
specification. All numerical solves, both corner choices, and the terminal
preprocessing/scans are included in the charge. -/
theorem run_spec (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v)) :
    PositiveSweep.Correct c (run hn hm c).value ∧
      (run hn hm c).ops ≤ G.nV*(n+m)+3*G.nE+G.nE*(edgeBudget G+1) := by
  let es := ordinaryList G (SparseNewton.Prepared.owners G)
  have eu : InnerEuler G c := by
    intro v hv; rw [normal.2 v hv]; exact ⟨2,rfl⟩
  obtain ⟨spec,time⟩ := scan_spec hn hm c normal.1 eu core es (fun _ h => (ordinaryList_spec _).mp h)
  have len : es.length ≤ G.nE := (List.length_filter_le ..).trans_eq List.length_finRange
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add_right (SparseNewton.Prepared.owner_table_ops G) _)
    (time.trans (Nat.mul_le_mul_right _ len))⟩
  change PositiveSweep.Correct c (scan hn hm c es).value
  cases res : (scan hn hm c es).value with
  | recurse child => exact (show Partial c es (.recurse child) from res ▸ spec)
  | frozen xs =>
    obtain ⟨edges,half⟩ := (show Partial c es (.frozen xs) from res ▸ spec)
    obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price c (pinned_minmax G (by omega) (by omega))
    exact ⟨fun e => (edges e).trans (and_congr_left fun _ => ordinaryList_spec e),
      half,F,best,half F best,slack⟩

/-- The entire sweep fits one full physical-graph allowance of the persistent
schedule, times a fourth power of the logarithmic factor. -/
theorem run_weighted (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v)) :
    let s := 5+G.nV+G.nE
    (run hn hm c).ops ≤ 3840000016*(1+Nat.clog 2 s)^4*PersistentCost.full s := by
  let s := 5+G.nV+G.nE
  let A := s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4
  have e : G.nE ≤ s := by dsimp [s]; omega
  have v : G.nV ≤ s := by dsimp [s]; omega
  have t := (SparseNewton.QueryBudget.terminal_count G).trans v
  have one : 1 ≤ s := by dsimp [s]; omega
  have log : 1 ≤ (1+Nat.clog 2 s)^4 := Nat.one_le_pow _ _ (by omega)
  have sA : s ≤ A := by
    dsimp [A]
    calc
      _ ≤ s^2 := by nlinarith only [one, Nat.mul_le_mul_left s one]
      _ ≤ s^2*(s.sqrt+1) := by nlinarith
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (s^2*(s.sqrt+1)) log]
  have a1 := one.trans sA
  have lift : s ≤ s*A := by nlinarith only [Nat.mul_le_mul_left s a1]
  apply (run_spec hn hm c normal core).2.trans
  calc
    _ ≤ s*s + 3*s + s*(3840000000*A + 3*s + 9) := by
      apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul v t) (Nat.mul_le_mul_left 3 e))
      apply Nat.mul_le_mul e
      change 3*(1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4)+3*G.nE+8+1 ≤ _
      have same : 3*(1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4) = 3840000000*A := by
        unfold A; ring
      rw [same]
      omega
    _ ≤ s*A + 3*(s*A) + s*(3840000000*A + 3*A + 9*A) := by
      gcongr
      omega
    _ = _ := by unfold PersistentCost.full PersistentCost.query; dsimp [A,s]; ring

end Multiflow.DoubleClique.Island.PositiveSweepWork
