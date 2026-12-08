import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedLeaf

/-! A failed bridge search and failed midpoint test leave a canonical
layout. Solve both color banks with rounded scalar probes, merge copied
edges, and check the combined half-grid reward against the parent price. -/
namespace Karzanov.DoubleClique.Island.RoundedCanonicalLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing ForkGridPhase
open CanonicalBankSolve CanonicalCuts.ColorTable LiveCore CutParity NoSleeves
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private tableCharge halve quota bankQuota from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankSolve
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private liftRows lift_load lift_value from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
open private fit upper from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf

variable {n m r : ℕ} {G : Network n m}

open RoundedMidpointLeaf (AnySquareFee SquareFee)

section Square
variable [NeZero r]
private def baseReport (Q : Network 2 r) (fee : SquareFee r := fun _ _ => 0) : Work ℕ :=
  let one := fun _ : Fin Q.nE => 1
  let a := (DirectPeel.prepare Q one 1).value
  if ∀i,a.capacity i=0 then ⟨2*a.gain,0⟩
  else let p := RoundedScalar.report (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) one
       ⟨p.value.2,p.ops+fee Q one⟩

private theorem base_exact (Q : Network 2 r) (fee : SquareFee r := fun _ _ => 0) : (baseReport Q fee).value=
    BoundedQuery.value (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) (fun _ => 1) := by
  let u := fun _ : Fin Q.nE=>1
  let a := (DirectPeel.prepare Q u 1).value
  let f := BoundedQuery.labels (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) u
  unfold baseReport
  dsimp only
  split
  · rename_i h
    have zero : pinnedCost a.capacity f=0 := by simp [pinnedCost,dualCost,show ∀i,a.capacity i=0 from h]
    have fee := a.offset f
    rw [zero,zero_add] at fee
    change 2*a.gain=EdgePriceQuery.bill u f
    have same : (EdgePriceQuery.bill u f:ℝ)=2*(a.gain:ℝ) := (EdgePriceQuery.bill_cast u f).trans (congrArg (2*·) fee)
    exact_mod_cast same.symm
  · exact RoundedScalar.scalar_value _ _ _

private def unitAt (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) : Work (Answer Q (fun _ => 1) 1) :=
  let one := fun _ : Fin Q.nE => 1
  let p := baseReport Q fee
  let rows := RoundedMidpointLeaf.square Q one (fun _ => le_rfl) eu p.value (base_exact Q fee).symm fee
  ⟨rows.value,p.ops+rows.ops⟩

private def onEq (P Q : Network 2 r) (same : P=Q) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) :
    Work (Answer Q (fun _ => 1) 1) :=
  let small := unitAt P (same.symm ▸ eu) fee
  ⟨same ▸ small.value,small.ops⟩

/-- The edge table supplied to the solver for each of the two color banks. -/
def indexedInput (Q : Network 2 r) : Network 2 r := snapshot Q

omit [NeZero r] in
theorem indexedInput_eq (Q : Network 2 r) : indexedInput Q = Q := snapshot_eq Q

private def indexedSquare (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) (fee : SquareFee r := fun _ _ => 0) : Work (Answer Q (fun _ => 1) 1) :=
  onEq (indexedInput Q) Q (indexedInput_eq Q) eu fee

end Square

private def bank (hr : 0<r) (d : Fin G.nE→ℕ) (eu : InnerEuler G d)
    (tag : Terminal n m→Terminal 2 r) (metric : ∀s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (fee : AnySquareFee := fun {_} _ _ => 0) :
    Work (Bank G d tag) := by
  letI : NeZero r := ⟨hr.ne'⟩
  let P := Pooling.network G tag
  let Q := UnitCopyRead.graph P d
  let sol := indexedSquare Q (UnitCopyRead.innerEuler P d (Pooling.innerEuler G tag d eu)) fee
  let merged := UnitCopyRead.mergeCopies P d sol.value.val
  let opt := UnitCopyRead.merge_opt P d sol.value.val sol.value.property
  let back := Pooling.readCountsWithWork G tag 1 merged
  have same : back.value=liftRows tag merged := by simpa [liftRows,back] using Pooling.readCountsWithWork_eq G tag 1 merged
  have fit : Feasible G d (interpret 1 back.value) := by
    rw [same]
    exact ⟨nonneg_interpret 1 _,fun e => (lift_load tag merged e).trans_le (opt.1.2 e)⟩
  refine ⟨⟨back.value,fit,?_⟩,sol.ops+back.ops+tableCharge G Q.nE⟩
  intro F feasible separated
  obtain ⟨H,nn,loads,val⟩ := Pooling.project_stock tag F feasible.1
    (fun z mem pos => ⟨separated z mem pos,metric _ _ (separated z mem pos)⟩)
  rw [same,lift_value tag metric,←val]
  exact opt.2 H ⟨nn,fun e => (loads e).trans (feasible.2 e)⟩

/-- Run both physical banks on any shared pair of Eulerian budgets. -/
private def candidate (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (Candidate G c d) := by
  let R := bank hn (d false) (eu false) redTag red_metric (@fee)
  let S := bank hm (d true) (eu true) blueTag blue_metric (@fee)
  let rows := R.value.rows++S.value.rows
  let result := RawPaths.rewardUnits rows
  let A := interpret 1 R.value.rows
  let B := interpret 1 S.value.rows
  have both : Feasible G (doubleCapacity (G:=G) c) (A++B) := by
    refine ⟨fun z hz => (List.mem_append.mp hz).elim (R.value.fit.1 _) (S.value.fit.1 _),fun e => ?_⟩
    have cap : (d false e:ℝ)+d true e≤2*c e := by exact_mod_cast fit e
    simpa [load,A,B,doubleCapacity] using (add_le_add (R.value.fit.2 e) (S.value.fit.2 e)).trans cap
  have good : Feasible G c (interpret 2 rows) := (halve _ _).symm ▸ feasible_half both
  refine ⟨⟨rows,good,result,rfl,?_⟩,R.ops+S.ops+6*rows.length+1⟩
  intro cuts
  have rv := bankQuota hn hm c d fit cuts false redTag (fun s t ne hs ht => by
    cases s <;> cases t <;> simp_all [redTag,terminalBlue]) R.value
  have sv := bankQuota hn hm c d fit cuts true blueTag (fun s t ne hs ht => by
    cases s <;> cases t <;> simp_all [blueTag,terminalBlue]) S.value
  have total : 2*terminalCeiling G c≤value A+value B := by
    apply le_trans _ (add_le_add rv sv)
    apply le_of_eq
    rw [terminalCeiling,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by cases h : terminalBlue t <;> simp [quota,h])
  refine ⟨good,fun J feas => (value_le_ceiling feas).trans ?_⟩
  change terminalCeiling G c≤value (interpret 2 (R.value.rows++S.value.rows))
  rw [halve,value_scale]
  have sum : value (A++B)=value A+value B := by simp [value]
  change terminalCeiling G c≤(1/2)*value (A++B)
  rw [sum]
  linarith


/-- Return the actually checked two-bank solution after an empty-cut
bridge miss. The classification supplies the isolating cuts needed
to prove that the computed reward passes the cached objective test. -/
def closedCanonical {c : Fin G.nE → ℕ} (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (empty : data.cut=[]) (mid : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ base=false)
    (miss : BridgeSearch.scan G=none) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (Answer G c 2) := by
  let tables := CanonicalCuts.ColorTable.prepare G
  let d := tables.value.capacity
  have layout := BridgeArchiveLeaf.layout_of_miss hn hm classify base data nd reach data.loopless
    (data.closed (by omega) (by omega)) empty mid miss
  have parity : tables.value.parity = true := tables.value.tested.trans (tables.value.same.symm ▸ evenTest_layout layout)
  have cuts : Cuts c d := by dsimp only [d]; rw [tables.value.same]; exact isolating_of_layout layout c data.one
  have shared (e) : d false e+d true e≤2*c e := by dsimp only [d]; rw [tables.value.same];exact fit c data.one e
  have even := (evenTest_iff tables.value.capacity).mp (tables.value.tested ▸ parity)
  let run := candidate (by omega) (by omega) c d shared even (@fee)
  let limit := upper (by omega) (by omega) c base data.attained
  let out := run.value.accept base limit
  have ok := run.value.accepts_of_cut cuts base data.attained limit
  exact ⟨out.get ok,tables.ops+run.ops+2⟩

end Karzanov.DoubleClique.Island.RoundedCanonicalLeaf
